(* BEC7_1777.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1777) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=00 d1=1 *)
Lemma bec7_1777_00 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LB_0RB---_1LF1RE_1RG0LF_0RG0LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1777_01 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RG_0LD1LE_1RF0LA_1LF1LA_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LG_0RD1RE_1LF0RA_1RF1RA_1LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1777_02 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RB_0LA---_0LF0LD_1LG1LE_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1777_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_1LA1RC_1LD0LA_0LB0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RF_1RA1LC_1RD0RA_0RB0LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=10 *)
Lemma bec7_1777_04 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RB1LD_0LB1RA_0RF0RE_1RG1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RD_1LB1RD_0RB1LA_0LF0LE_1LG1LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D C [0;0] [1;0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1777_05 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1LD_1RE1LG_1LA1LE_0RB1RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1777_06 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LG1LD_1LE1LB_1LA0LG_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1777_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1LE1LB_1LA1LG_0RB1RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1777_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA1LD_1RC1LB_1LA1LE_0RG1RA_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1777_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LA1RD_1RC0RD_0LF0LA_---0RB_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RA1LD_1LC0LD_0RF0RA_---0LB_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1777_10 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0LC_1RA0RG_1RD1RF_0RE---_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0RC_1LA0LG_1LD1LF_0LE---_0LE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1777_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0RD_1RC1RD_0LA1LC_0RG1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA0LD_1LC1LD_0RA1RC_0LG1LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1777_12 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RA0LA_0RF1LF_1RG1LB_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1777_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_1LF0LG_0RE0RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1777_14 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1RC0LF_---1LG_0RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1777_15 : ~halts (TM_from_str "1RB0LE_1RC1LC_0LD0RC_1RF1LA_1LD0LG_1RC1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1777_16 : ~halts (TM_from_str "1RB0LE_1RC1LF_0LD1RE_1LB1LD_1RC0RE_---0LG_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D E C [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1777_17 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RC_0LD0LA_1RF1LA_1RG---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LC_0RD0RA_1LF1RA_1LG---_0RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1777_18 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0LE_0RF1LC_1RD0LC_1RG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0RE_0LF1RC_1LD0RC_1LG0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1777_19 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD1LC_0LB0RD_1LF0LA_1RC0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_1777_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RE_0LF1LA_0RC0RE_0LB0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LE_0RF1RA_0LC0LE_0RB0RD_---1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E F D [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1777_21 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RC_1LA0RC_0LF1LD_0LA1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LC_1RA0LC_0RF1RD_0RA1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_1777_22 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RE1LA_0RB0RG_1LF0LE_1LA0LE_1RA---") c0.
Proof. solve_bec7_vm 1000%N 4%nat F D B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1777_23 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RA0LD_0RC0LE_1LF---_1LA1RF_0RB1LB") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1777_24 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RD1RC_1RE0RB_1LA0RD_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_1LD1LC_1LE0LB_1RA0LD_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
