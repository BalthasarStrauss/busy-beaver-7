(* BEC7_454.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 454) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_454_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1RG_1RE0LA_1RD1LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_454_01 : ~halts (TM_from_str "1RB0LF_1RC1LD_0LD1RG_1RE1RD_1LA0RD_0LA1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0RD1LG_1LE1LD_1RA0LD_0RA1RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_454_02 : ~halts (TM_from_str "1RB0LG_0LB1RC_0LD1RA_1RF1RE_1RF---_1LA0RD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB1LC_0RD1LA_1LF1LE_1LF---_1RA0LD_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_454_03 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_454_04 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD---_1LE0RC_0LE1LA_1RA1LF_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD---_1RE0LC_0RE1RA_1LA1RF_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_454_05 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD1LC_0LB0RD_0LF0RA_1LC1LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_454_06 : ~halts (TM_from_str "1RB0LG_0RC1RD_0LC1LA_1LE0RE_0RF1RE_1LC0RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_0RC1RA_1RE0LE_0LF1LE_1RC0LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_454_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_0RB1LB_0RB1RA_1RD---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_454_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1LC_1LE1LF_1LA---_0RB1RA_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_454_09 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RC_0RB1LE_1LG1LF_0RG0LB_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_454_10 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1RD_1RD1LF_0LA0LD_---1LA") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_454_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_1RE0LE_1LF1RC_1LA0RD_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_454_12 : ~halts (TM_from_str "1RB0LG_1RC1LG_1RD---_1RE1LD_0LF0RE_1RD1LA_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_454_13 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD1RA_1RC1LE_1LG0LF_0LE---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_454_14 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RD1LD_0LE---_1LF0LE_1LG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=011 *)
Lemma bec7_454_15 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RF1LD_1LE0LF_1LC0LG_0LD1RA_---1RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat D A A [1] [0] [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_454_16 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LF1LD_1RC0LE_0LD0LG_1RA1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_454_17 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LB_0LF---_0LG---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_454_18 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LB_0LF1RB_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_454_19 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RG_0LF---_1LC0LB_1RA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_454_20 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1RE1LF_0LF1LE_0LG---_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_454_21 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1RD_1LC0LB_1LF1LB_0LD---_1RA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_454_22 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LD1LB_0LE0LG_1RA1LD_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_454_23 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LD0RB_0LE0LG_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_454_24 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RA0LD_1RC1LE_1RF0LB_0LD1LF_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
