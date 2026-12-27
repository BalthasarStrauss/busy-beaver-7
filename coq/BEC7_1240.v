(* BEC7_1240.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1240) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1240_00 : ~halts (TM_from_str "1RB1LB_1LC0LE_---1LD_1RA0LD_1RF0RE_1RG1RE_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RE_---1RD_1LA0RD_1LF0LE_1LG1LE_0RC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1240_01 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_0LE1RF_0RF---_1LG0LF_0RA1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1240_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RC_1RE1RA_1LF1RD_0RG0LF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LC_1LE1LA_1RF1LD_0LG0RF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1240_03 : ~halts (TM_from_str "1RB1LC_0LA1LG_0LD1LA_0LE---_1RF1LD_1RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1240_04 : ~halts (TM_from_str "1RB1LC_0LC1LE_0LA0RD_1LA---_1RF1LE_1RG0RF_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1240_05 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RE0LD_0LC0RE_1LB0RF_1RB1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LE0RD_0RC0LE_1RB0LF_1LB1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1240_06 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LA_1RA1LE_---1LF_1RC0LG_0RF0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1240_07 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LG---_1RB0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1240_08 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LC_1LA0LE_1RA0LF_1RD0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1240_09 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_1LF0RE_1RF0LG_---0LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1240_10 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0LF_1LA0LA_1RA0RE_0LG1RC_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1240_11 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD0RF_1LE1RD_0LA0LE_1LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD0LF_1RE1LD_0RA0RE_1RA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1240_12 : ~halts (TM_from_str "1RB1LD_1LC---_1LD1RC_1LE0LD_1RF0RA_0RC0RG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1RD1LC_1RE0RD_1LF0LA_0LC0LG_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1240_13 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RA1LB_1RE0LD_0RE1RF_1LC0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1240_14 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RC_1RE0LB_1RC1LE_---1LG_1RE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1240_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RB1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LB1LF_0LE1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1240_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_0RB1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1240_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RB0LE_1RD0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1240_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_1RC1LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1240_19 : ~halts (TM_from_str "1RB1LE_0LC---_0RE1RD_1RE0LG_0LF0RC_1LG0LA_1LD0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1240_20 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_0LE0LF_1LA0LE_0LG1RE_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1240_21 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_0LE0RD_0RF0LF_1RB0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1240_22 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_---0LF_1RB0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1240_23 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_1LC0LF_1RB0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1240_24 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_1RB0LF_1LC0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1;1] [1;1] 5000%N. Qed.
