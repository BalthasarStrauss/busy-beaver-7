(* BEC7_1267.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1267) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1267_00 : ~halts (TM_from_str "1RB0LG_0RC1RF_0LD---_1LE0RE_1LA1LF_0RD0RB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_0RD---_1RE0LE_1RA1RF_0LD0LB_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1267_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_1RD1LF_1RC0LA_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1267_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RE1LF_1RB0LA_1RE0RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1267_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1LB0RC_0RF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1267_04 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RE0LD_1LB0LC_---0RF_0LG1RC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_1LE0RD_1RB0RC_---0LF_0RG1LC_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1267_05 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RA_1RE0RB_1LF1RE_0LA0LF_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LA_1LE0LB_1RF1LE_0RA0RF_1RF1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1267_06 : ~halts (TM_from_str "1RB0LG_1RC0LB_0LD0RC_0RA1LE_1LF1LA_1RC1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1267_07 : ~halts (TM_from_str "1RB0LG_1RC0LB_0LD0RC_0RE1LE_1RF1LA_1RC1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1267_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RB_1LA0LE_0LD1LC_0LA0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LB_1RA0RE_0RD1RC_0RA0LB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1267_09 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_---0LF_1LD1RG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1267_10 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1RF_1LF---_0LA1RG_0RE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1267_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_0RD0LE_1RB1LF_1LA0LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1267_12 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LC0RF_1RG1RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1267_13 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RF1LD_0LE0LB_1LF1RB_1RA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1267_14 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_1RD1LE_---1LF_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1267_15 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LG1LD_0LE---_1RF1RG_1RB1LG_1LF0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1267_16 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RF0LD_1RE---_1LF1LC_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1267_17 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RF1LD_0LE---_1LF1LC_1RG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1267_18 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RD0LD_1RA0LE_0RF1LF_1RG1LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1267_19 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE0LD_1LB1LG_1RA1LC_1RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1267_20 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1LE1RF_1RB1LB_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1267_21 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LG1LD_0LE0LE_1LF0LC_1RA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1267_22 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RC_0LC0LE_0LF1LE_1LG0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1267_23 : ~halts (TM_from_str "1RB0RA_0RC0LC_1LD0LA_1LE---_1RG0LF_0LC0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1267_24 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD0LC_1LE1LB_1RF1LC_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
