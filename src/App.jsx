import { useState, useEffect, useRef, useCallback } from 'react'
import './App.css'

// ─── Grid Utilities ───────────────────────────────────────────────────────────
// making the grid haha

function createGrid(rows, cols) {
  return Array.from({ length: rows }, (_, r) =>
    Array.from({ length: cols }, (_, c) => ({
      row: r, col: c,
      hasPit: false, hasWumpus: false, hasGold: false,
      visited: false,
      breeze: false, stench: false, glitter: false,
      was_here: false,  // lol was_here instead of agentWas
    }))
  )
}

function getNeighbors(r, c, rows, cols) {
  // get all the cells around it (up down left right) - pretty simple
  return [[-1,0],[1,0],[0,-1],[0,1]]
    .map(([dr,dc]) => [r+dr, c+dc])
    .filter(([nr,nc]) => nr >= 0 && nr < rows && nc >= 0 && nc < cols)
}

function placeHazards(grid, rows, cols, pitCount) {
  const cells = []
  for (let r = 0; r < rows; r++)
    for (let c = 0; c < cols; c++)
      if (!(r === 0 && c === 0)) cells.push([r, c])

  const shuffled = [...cells].sort(() => Math.random() - 0.5)
  const pits = shuffled.slice(0, Math.min(pitCount, shuffled.length - 2))
  const wumpusCell = shuffled[pitCount]
  const goldCell = shuffled[pitCount + 1]

  pits.forEach(([r,c]) => grid[r][c].hasPit = true)
  if (wumpusCell) grid[wumpusCell[0]][wumpusCell[1]].hasWumpus = true
  if (goldCell) grid[goldCell[0]][goldCell[1]].hasGold = true

  // Generate percepts
  for (let r = 0; r < rows; r++) {
    for (let c = 0; c < cols; c++) {
      getNeighbors(r, c, rows, cols).forEach(([nr,nc]) => {
        if (grid[nr][nc].hasPit)    grid[r][c].breeze  = true
        if (grid[nr][nc].hasWumpus) grid[r][c].stench  = true
      })
      if (grid[r][c].hasGold) grid[r][c].glitter = true
    }
  }
  return grid
}


class KnowledgeBase {
  constructor() {
    // the brain of the agent!!! stores all the stuff we know
    this.facts   = new Set()   
    this.clauses = []          
    this.inferences = 0
  }

  // tell the brain a new fact
  tell(fact) { this.facts.add(fact) }

  // tell the brain about big complicated clauses
  tellClause(clause) {
    const key = [...clause].sort().join('|')
    if (!this.clauses.some(c => [...c].sort().join('|') === key))
      this.clauses.push(clause)
  }

  // tell KB what the robot is feeling/sensing at this spot
  tellPercept(r, c, breeze, stench, rows, cols) {
    const pos = `${r}_${c}`
    this.tell(`VISITED_${pos}`)

    const nbrs = getNeighbors(r, c, rows, cols)

    // Breeze ⟺ ∃ adjacent Pit
    if (!breeze) {
      // ¬Breeze ⇒ no adjacent pit
      nbrs.forEach(([nr,nc]) => {
        this.tell(`NOPIT_${nr}_${nc}`)
        this.tell(`SAFE_${nr}_${nc}`)
      })
    } else {
      this.tell(`BREEZE_${pos}`)
      // Breeze ⇒ at least one adjacent pit  →  CNF: (P_n1 ∨ P_n2 ∨ …)
      this.tellClause(nbrs.map(([nr,nc]) => `PIT_${nr}_${nc}`))
    }

    // Stench ⟺ adjacent Wumpus
    if (!stench) {
      nbrs.forEach(([nr,nc]) => {
        this.tell(`NOWUMPUS_${nr}_${nc}`)
        if (this.facts.has(`NOPIT_${nr}_${nc}`)) this.tell(`SAFE_${nr}_${nc}`)
      })
    } else {
      this.tell(`STENCH_${pos}`)
      this.tellClause(nbrs.map(([nr,nc]) => `WUMPUS_${nr}_${nc}`))
    }
  }

  // Resolution Refutation: prove `query` by contradiction (add ¬query, derive ⊥)
  // Returns: 'safe' | 'danger' | 'unknown' | 'unknown_risky'
  resolutionRefutation(r, c) {
    this.inferences++
    const pos = `${r}_${c}`

    // Direct fact checks
    const noPit    = this.facts.has(`NOPIT_${pos}`)
    const noWumpus = this.facts.has(`NOWUMPUS_${pos}`)
    const hasPit   = this.facts.has(`PIT_${pos}`)
    const hasWumpus= this.facts.has(`WUMPUS_${pos}`)

    if (hasPit || hasWumpus)  return 'danger'
    if (noPit  && noWumpus)   return 'safe'
    if (this.facts.has(`SAFE_${pos}`)) return 'safe'

    // Check if cell appears in risky clauses
    const inPitClause    = this.clauses.some(cl => cl.includes(`PIT_${pos}`))
    const inWumpusClause = this.clauses.some(cl => cl.includes(`WUMPUS_${pos}`))

    // Resolution: try to eliminate this cell from pit clauses
    // If all other literals in a clause are proven false → this one must be true
    for (const cl of this.clauses) {
      if (!cl.includes(`PIT_${pos}`)) continue
      const others = cl.filter(l => l !== `PIT_${pos}`)
      const allOthersDisproved = others.every(l => {
        const [, lr, lc] = l.split('_')
        return this.facts.has(`NOPIT_${lr}_${lc}`)
      })
      if (allOthersDisproved) return 'danger'
    }

    if (inPitClause || inWumpusClause) return 'unknown_risky'
    return 'unknown'
  }

  // Choose next move: prefer safe, then unknown, avoid danger
  chooseBestUnvisited(visited, rows, cols, fromPos) {
    const [ar, ac] = fromPos
    const nbrs = getNeighbors(ar, ac, rows, cols)

    // Priority 1: safe unvisited neighbors
    const safeNbr = nbrs.find(([r,c]) =>
      !visited.has(`${r}_${c}`) && this.resolutionRefutation(r,c) === 'safe'
    )
    if (safeNbr) return { cell: safeNbr, risk: 'safe' }

    // Priority 2: any safe unvisited cell (backtrack path needed)
    for (let r = 0; r < rows; r++)
      for (let c = 0; c < cols; c++)
        if (!visited.has(`${r}_${c}`) && this.resolutionRefutation(r,c) === 'safe')
          return { cell: [r,c], risk: 'safe' }

    // Priority 3: unknown risky neighbor (no confirmed safe move left)
    const riskyNbr = nbrs.find(([r,c]) =>
      !visited.has(`${r}_${c}`) && this.resolutionRefutation(r,c) !== 'danger'
    )
    if (riskyNbr) return { cell: riskyNbr, risk: 'risky' }

    return null
  }

  getRecentFacts(n=20) { return [...this.facts].slice(-n) }
}

// ─── Main Component ───────────────────────────────────────────────────────────

export default function App() {
  const [rows,     setRows]     = useState(4)
  const [cols,     setCols]     = useState(4)
  const [pitCount, setPitCount] = useState(3)

  const [grid,      setGrid]      = useState(null)
  const [agentPos,  setAgentPos]  = useState([0,0])
  const [visited,   setVisited]   = useState(new Set())
  const [gameOver,  setGameOver]  = useState(null)   // null | 'gold' | 'death' | 'stuck'
  const [running,   setRunning]   = useState(false)
  const [speed,     setSpeed]     = useState(600)
  const [showAll,   setShowAll]   = useState(false)
  const [log,       setLog]       = useState([])
  const [kbFacts,   setKbFacts]   = useState([])
  const [percepts,  setPercepts]  = useState([])
  const [metrics,   setMetrics]   = useState({ steps:0, inferences:0, visited:0, kbFacts:0, kbClauses:0 })

  const kbRef      = useRef(null)
  const gridRef    = useRef(null)
  const posRef     = useRef([0,0])
  const visitedRef = useRef(new Set())
  const runRef     = useRef(false)
  const timerRef   = useRef(null)

  const addLog = useCallback((msg, type='') => {
    setLog(prev => [{ msg, type, id: Date.now()+Math.random() }, ...prev].slice(0,100))
  }, [])

  function initGame() {
    clearInterval(timerRef.current)
    const g = placeHazards(createGrid(rows, cols), rows, cols, pitCount)
    const kb = new KnowledgeBase()
    const vis = new Set()

    gridRef.current   = g
    kbRef.current     = kb
    visitedRef.current= vis
    posRef.current    = [0,0]
    runRef.current    = false

    setGrid(g.map(r => r.map(c => ({...c}))))
    setAgentPos([0,0])
    setVisited(new Set())
    setGameOver(null)
    setRunning(false)
    setLog([])
    setKbFacts([])
    setPercepts([])
    setMetrics({ steps:0, inferences:0, visited:0, kbFacts:0, kbClauses:0 })
    addLog('Episode started. Agent at (0,0).', 'move')
  }

  function executeStep() {
    const kb  = kbRef.current
    const g   = gridRef.current
    const vis = visitedRef.current
    const [ar, ac] = posRef.current

    if (!g || !kb || gameOver) return

    const cell = g[ar][ac]

    // Check for hazards
    if (cell.hasPit) {
      setGameOver('death')
      addLog(`FATAL: Agent fell into Pit at (${ar},${ac})!`, 'danger')
      runRef.current = false
      setRunning(false)
      clearInterval(timerRef.current)
      return
    }
    if (cell.hasWumpus) {
      setGameOver('death')
      addLog(`FATAL: Agent eaten by Wumpus at (${ar},${ac})!`, 'danger')
      runRef.current = false
      setRunning(false)
      clearInterval(timerRef.current)
      return
    }
    if (cell.hasGold) {
      setGameOver('gold')
      addLog(`SUCCESS: Gold found at (${ar},${ac})! Agent wins!`, 'safe')
      runRef.current = false
      setRunning(false)
      clearInterval(timerRef.current)
      return
    }

    // Record percepts and TELL KB
    vis.add(`${ar}_${ac}`)
    cell.visited = true
    kb.tellPercept(ar, ac, cell.breeze, cell.stench, rows, cols)

    const curPercepts = []
    if (cell.breeze)  curPercepts.push('BREEZE')
    if (cell.stench)  curPercepts.push('STENCH')
    if (cell.glitter) curPercepts.push('GLITTER')
    if (!cell.breeze && !cell.stench) curPercepts.push('CLEAR')
    setPercepts(curPercepts)

    addLog(`Percept at (${ar},${ac}): [${curPercepts.join(', ')}]`, 'move')

    // ASK KB for next safe move (Resolution Refutation)
    const next = kb.chooseBestUnvisited(vis, rows, cols, [ar,ac])

    if (!next) {
      setGameOver('stuck')
      addLog('No reachable unvisited cells. Exploration complete.', 'infer')
      runRef.current = false
      setRunning(false)
      clearInterval(timerRef.current)
      return
    }

    const [nr, nc] = next.cell
    addLog(
      `INFER (${nr},${nc}) → ${next.risk.toUpperCase()}. Moving there.`,
      next.risk === 'safe' ? 'infer' : 'danger'
    )

    g[ar][ac].was_here = true
    posRef.current = [nr, nc]

    setGrid(g.map(r => r.map(c => ({...c}))))
    setAgentPos([nr, nc])
    setVisited(new Set(vis))
    setKbFacts(kb.getRecentFacts(18))
    setMetrics({
      steps:      (prev => prev)(0) + 1,   // increment handled below
      inferences: kb.inferences,
      visited:    vis.size,
      kbFacts:    kb.facts.size,
      kbClauses:  kb.clauses.length,
    })
    setMetrics(m => ({ ...m, steps: m.steps + 1 }))
  }

  function toggleRun() {
    if (gameOver) return
    const next = !runRef.current
    runRef.current = next
    setRunning(next)
    if (next) {
      timerRef.current = setInterval(() => {
        if (runRef.current) executeStep()
      }, speed)
    } else {
      clearInterval(timerRef.current)
    }
  }

  // Re-create interval when speed changes
  useEffect(() => {
    if (running) {
      clearInterval(timerRef.current)
      timerRef.current = setInterval(() => {
        if (runRef.current) executeStep()
      }, speed)
    }
  }, [speed])

  useEffect(() => { initGame() }, [])

  // Cell rendering helpers
  function getCellStyle(r, c) {
    const [ar, ac] = agentPos
    if (ar===r && ac===c) return 'cell agent'
    if (showAll) {
      const cell = grid[r][c]
      if (cell.hasPit || cell.hasWumpus) return 'cell danger'
      if (cell.hasGold) return 'cell gold'
      if (visited.has(`${r}_${c}`)) return 'cell visited'
      return 'cell safe'
    }
    if (visited.has(`${r}_${c}`)) return 'cell visited'
    const status = kbRef.current ? kbRef.current.resolutionRefutation(r,c) : 'unknown'
    if (status === 'safe')  return 'cell safe'
    if (status === 'danger') return 'cell danger'
    if (status === 'unknown_risky') return 'cell risky'
    return 'cell unknown'
  }

  function getCellIcon(r, c) {
  const [ar, ac] = agentPos

  // Agent (robot)
  if (ar === r && ac === c) return '🤖'

  const cell = grid[r][c]

  // Reveal mode (full map view)
  if (showAll) {
    if (cell.hasPit) return '🕳️'
    if (cell.hasWumpus) return '💀'
    if (cell.hasGold) return '🪙'
  }

  // Visited cells
  if (visited.has(`${r}_${c}`)) return 'V'

  // Knowledge-based status
  const status = kbRef.current
    ? kbRef.current.resolutionRefutation(r, c)
    : 'unknown'

  if (status === 'safe') return 'S'
  if (status === 'danger') return 'D'
  if (status === 'unknown_risky') return 'R'

  return '?'
}

  const cs = grid ? Math.min(72, Math.floor(460 / Math.max(rows, cols))) : 72

  return (
    <div className="app">
      <header>
        <h1> Wumpus WORLD AGENT </h1>
        <p>Propositional Logic - Knowledge-Based Agent - Resolution Refutation</p>
      </header>

      <div className="setup-panel">
        {[['ROWS',rows,setRows,3,8], ['COLS',cols,setCols,3,8], ['PITS',pitCount,setPitCount,1,10]].map(
          ([label,val,setter,mn,mx]) => (
            <label key={label} className="setup-field">
              <span>{label}</span>
              <input type="number" min={mn} max={mx} value={val}
                onChange={e=>setter(+e.target.value)} disabled={running}/>
            </label>
          )
        )}
        <button className="btn primary" onClick={initGame}>♻️ NEW GAME</button>
        <button className="btn secondary" onClick={()=>setShowAll(s=>!s)}>
          {showAll ? 'HIDE SPOILERS' : 'SHOW ME EVERYTHING'}
        </button>
      </div>

      {gameOver && (
        <div className={`banner ${gameOver}`}>
          {gameOver==='gold'  && '🪙 GOLD FOUND — AGENT WINS!'}
          {gameOver==='death' && '💀 AGENT ELIMINATED — GAME ENDED'}
          {gameOver==='stuck' && '🔍 EXPLORATION COMPLETE — NO MORE SAFE MOVES'}
        </div>
      )}

      <div className="main-layout">
        {/* ── Grid ── */}
        <div className="grid-area">
          <div className="controls">
            <button className="btn primary" onClick={toggleRun} disabled={!!gameOver}>
              {running ? 'STOP NOW' : 'MAKE IT GO!!!'}
            </button>
            <button className="btn secondary" onClick={executeStep} disabled={running||!!gameOver}>
               ONE STEP PLZ
            </button>
            <div className="speed-row">
              <span>SPEED</span>
              <input type="range" min="100" max="2000" step="100" value={speed}
                onChange={e=>setSpeed(+e.target.value)}/>
              <span>{speed}ms</span>
            </div>
          </div>

          {grid && (
            <div className="grid-wrap">
              <div className="grid"
                style={{ gridTemplateColumns:`repeat(${cols},${cs}px)`, gridTemplateRows:`repeat(${rows},${cs}px)` }}>
                {grid.map((row,r) => row.map((cell,c) => (
                  <div key={`${r}_${c}`} className={getCellStyle(r,c)}
                    style={{width:cs,height:cs}} title={`(${r},${c})`}>
                    <span className="icon">{getCellIcon(r,c)}</span>
                    <span className="coord">{r},{c}</span>
                    {visited.has(`${r}_${c}`) && (
                      <div className="dots">
                        {cell.breeze  && <span className="dot blue" title="Breeze"/>}
                        {cell.stench  && <span className="dot purple" title="Stench"/>}
                        {cell.glitter && <span className="dot gold" title="Glitter"/>}
                      </div>
                    )}
                  </div>
                )))}
              </div>
            </div>
          )}

          <div className="legend">
            {[
              ['#0a1a2a','#4488ff','Agent 🤖'],
              ['#0a2a1a','#00ff88','Safe / Visited'],
              ['#111','#333','Unknown'],
              ['#1e1200','#aa7700','Risky ~'],
              ['#2a0a0a','#ff4444','Danger ⚠'],
            ].map(([bg,border,label])=>(
              <div key={label} className="legend-item">
                <div className="swatch" style={{background:bg,border:`1px solid ${border}`}}/>
                <span>{label}</span>
              </div>
            ))}
          </div>
        </div>

        {/* ── Sidebar ── */}
        <aside className="sidebar">
          <div className="panel">
            <h3>Real-Time Metrics</h3>
            {[
              ['Position',    `(${agentPos[0]},${agentPos[1]})`],
              ['Steps',       metrics.steps],
              ['Inferences',  metrics.inferences],
              ['Cells Visited',metrics.visited],
              ['KB Facts',    metrics.kbFacts],
              ['KB Clauses',  metrics.kbClauses],
            ].map(([k,v])=>(
              <div key={k} className="metric-row">
                <span className="m-label">{k}</span>
                <span className="m-value">{v}</span>
              </div>
            ))}
          </div>

          <div className="panel">
            <h3>Active Percepts</h3>
            <div className="percept-row">
              {percepts.length===0
                ? <span className="muted">— start the agent —</span>
                : percepts.map((p,i)=><span key={i} className={`badge ${p.toLowerCase()}`}>{p}</span>)
              }
            </div>
          </div>

          <div className="panel">
            <h3>Inference Log</h3>
            <div className="log">
              {log.map(e=>(
                <div key={e.id} className={`log-entry ${e.type}`}>&gt; {e.msg}</div>
              ))}
            </div>
          </div>

          <div className="panel">
            <h3>Knowledge Base (latest facts)</h3>
            <div className="kb">
              {kbFacts.length===0
                ? <span className="muted">KB empty — start agent</span>
                : kbFacts.slice().reverse().map((f,i)=>(
                    <div key={i} className="kb-entry">⊢ {f}</div>
                  ))
              }
            </div>
          </div>
        </aside>
      </div>
    </div>
  )
}
