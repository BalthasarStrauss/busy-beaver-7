(* BEC7_1064.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1064) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1064_00 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LA1RD_0LE1LD_1LF0LG_0LC---_0RB1RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1064_01 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LD1LC_1RB1LG_0LF0RE_0RA---_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1064_02 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LC1RD_1RF1LE_---1LA_0RG0RC_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0RC1LD_1LF1RE_---1RA_0LG0LC_1RB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1064_03 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1LC_1RA1LE_0LG0LF_1RB0RB_1RD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1064_04 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RD_1LA1LD_0RB1RE_0LG0LA_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1064_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_1LE0LG_0LC0LC_0RB1RA_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1064_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1RF_1RE1LD_1RB0LA_1RE0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1LF_1LE1RD_1LB0RA_1LE0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1064_07 : ~halts (TM_from_str "1RB0LD_1RC0RC_0LD1RC_1RG0RE_1LF1RE_1LD0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_0RD1LC_1LG0LE_1RF1LE_1RD0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1064_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_0RD1RC_1LE1RA_1LF0RG_1RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_0LD1LC_1RE1LA_1RF0LG_1LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1064_09 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LA0RD_0RC1LE_1LA0LF_1LB1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1064_10 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB1LB_1LA0RG_0RB1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1064_11 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RF1LD_0RA1LA_1RC0LG_1RG---_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1064_12 : ~halts (TM_from_str "1RB0LE_0LC1RD_---1LA_1LA0RD_0LG1LF_1LG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1064_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LA1RC_1LD0LE_---0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RF_1RA1LC_1RD0RE_---0LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_1064_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0LG_1LA---_0RF0RE_1LG1RE_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD0RG_1RA---_0LF0LE_1RG1LE_0RC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E C A [0;0] [1;1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1064_15 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LC0LD_1RE1LD_1RA1RF_1RA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LB_0RC0RD_1LE1RD_1LA1LF_1LA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1064_16 : ~halts (TM_from_str "1RB0LE_1LC0RF_---1LD_1LE0LG_1LA0RD_0RB1RA_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1064_17 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1LD_1LB0RC_1LA1LF_1LA---_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1064_18 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RD0LC_1RE---_0RF0RC_1LB0LF_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LD0RC_1LE---_0LF0LC_1RB0RF_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1064_19 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1RC_1LA0RC_0LF0RE_1LD0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1LC_1RA0LC_0RF0LE_1RD0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1064_20 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RG_1LE1RC_0LA0RF_1LD1RC_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LG_1RE1LC_0RA0LF_1RD1LC_0LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1064_21 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD1RF_1RA1LD_1RB0LD_0RC0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD1LF_1LA1RD_1LB0RD_0LC0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1064_22 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RF_1LE1RD_0RC0LE_0LA0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LF_1RE1LD_0LC0RE_0RA0LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1064_23 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LC0LF_1LG1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1064_24 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_1RF0LG_0LG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.
