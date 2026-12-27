(* BEC7_393.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 393) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_393_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA0RD_1RC1RE_1RF0RC_0RD---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA0LD_1LC1LE_1LF0LC_0LD---_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_393_01 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RD1LB_1RA0RD_1LF0LG_0LC0LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_393_02 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD0LC_0RE0LA_1RF0RE_1RB0RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD0RC_0LE0RA_1LF0LE_1LB0LF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_393_03 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RD0LC_1LB1LE_1RF0RE_1RA0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_0LD0RC_1RB1RE_1LF0LE_1LA0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_393_04 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0RF1LE_1LF0RF_0LA1LF_0LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_393_05 : ~halts (TM_from_str "1RB0LG_1RC0LC_1RD1RE_1LE0LE_1RF1LD_0LA0RF_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_393_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA0LF_0LB---_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_393_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1RD_1LF1LF_0LA0LD_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_393_08 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0RF_1RF1LD_1RD1RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_393_09 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_0LE---_1RA1LD_1RA1LG_1LF0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_393_10 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1LF0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_393_11 : ~halts (TM_from_str "1RB0RA_0LC0LG_0LD1LC_1RE0LF_1RA1LE_0LB1LD_---0RA") c0.
Proof. solve_bec7_vm 1000%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_393_12 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF0LD_1LE1LD_0LC---_1RA1LC_0RF0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat C A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_393_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LG_1RF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_393_14 : ~halts (TM_from_str "1RB0RA_0LC0RE_0LD1LB_1RE1LG_1LF0LB_1RA1LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_393_15 : ~halts (TM_from_str "1RB0RA_0LC1LB_0RD0LD_1RA1RE_1LF---_0LG1LE_0RD0LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_393_16 : ~halts (TM_from_str "1RB0RA_0LC1LB_0RF0LD_1RA1RE_1LF---_0LG1LE_0RD0LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_393_17 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1RD_0LE---_1RA1LF_1LG1LB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_393_18 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF---_0LG---_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_393_19 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RG_0LF---_0LG---_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_393_20 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1LE1LB_0LF1LB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_393_21 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LG1LD_1LE1LD_1LF1LD_0RB0LF_1LA---") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_393_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0LF0RD_1LC0LG_---0LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_393_23 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_1LF0LE_1LG---_1LC1LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_393_24 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RE1LF_---1RA_0RF0LG_1RB0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.
