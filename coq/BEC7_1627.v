(* BEC7_1627.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1627) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1627_00 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LF0RD_1LE1LD_0LB0RG_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1627_01 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1RG_0LB0RC_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1627_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LC1LG_1LF---_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1627_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RC1LD_0LB1LE_1RA1LE_0LG0RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1627_04 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RF1LD_0LE---_1LC1LG_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1627_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_1RE1LE_1LF0LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1627_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB---_1RA1LF_1LE0LF_0LD0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1627_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1LD_0LB---_1RF0LE_0RF0RA_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1627_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LG1LD_0LE---_0LF1LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1627_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RE0LD_0LC0LE_1LF1RG_---1LC_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LE0RD_0RC0RE_1RF1LG_---1RC_1RB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1627_10 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_1RB0LG_1LE0LF_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1627_11 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_1LE1RF_0RF---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1627_12 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_1LE1RF_1RD---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1627_13 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB0LG_1RA1LE_0RD0RE_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1627_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF1LD_0LE0LB_1LC0LG_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1627_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG1LD_1RE0LF_---1LD_1LC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1627_16 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD1LB_1LE1LD_1RF1RG_---1RA_1LC0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1627_17 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0LE_0RB1LC_0LD1LF_1RG1RA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1627_18 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD---_0RG1LE_1RG1LF_0LB0RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1627_19 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_1LG0LE_1LG0LF_1RD---_1LB0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1627_20 : ~halts (TM_from_str "1RB0RB_0LC0RA_1RE1LD_1LE1LC_1RF0RG_1LC1RB_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1627_21 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0LA_1LE1RC_1RA0LF_1LD0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD0RA_1RE1LC_1LA0RF_1RD0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1627_22 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0RG_1LE1RD_0LF0LE_0RA1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD0LG_1RE1LD_0RF0RE_0LA1RE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1627_23 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LC1LD_1RD1RE_0RF1LA_1RG---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LB_0RC1RD_1LD1LE_0LF1RA_1LG---_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1627_24 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_1RG1RF_1RD0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_1LG1LF_1LD0LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
