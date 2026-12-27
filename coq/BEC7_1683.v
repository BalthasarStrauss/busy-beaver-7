(* BEC7_1683.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1683) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1683_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA1RF_1LD0LA_1RD0LB_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA1LF_1RD0RA_1LD0RB_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1683_01 : ~halts (TM_from_str "1RB0LE_1LC0LB_0RD1LB_1RE1RD_1LC0RF_0RA1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RB_0LD1RB_1LE1LD_1RC0LF_0LA1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1683_02 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RE0LD_1LA---_1LG1RF_0RA0RF_1LD0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1683_03 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0LC_1RA0RG_0RF1RE_1RD---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0RC_1LA0LG_0LF1LE_1LD---_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1683_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0RD_1RC1RD_0LA1LC_1RG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA0LD_1LC1LD_0RA1RC_1LG1LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1683_05 : ~halts (TM_from_str "1RB0LE_1RC0LF_0LD0RE_1RA1LD_0RC0LD_1LB1LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F E C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1683_06 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RC_0LA1LD_1RG1LB_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1683_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LC1LD_1LG0LE_1LA1RE_0RB1RG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1683_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1LE_1LE---_1LA1LF_0RC1LD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1683_09 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LG_1RC0LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1683_10 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1RB0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1683_11 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0LF_1LA1LE_---1LB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1683_12 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RF_1RF0LE_0LA1LC_1RC1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LF_1LF0RE_0RA1RC_1LC1LB_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1683_13 : ~halts (TM_from_str "1RB0LF_0LB0RC_1LD0RG_1RE0LD_0RF1RE_1LC1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1RD0LG_1LE0RD_0LF1LE_1RC1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1683_14 : ~halts (TM_from_str "1RB0LF_0LC0RG_---1LD_1LE1RF_0RA0LE_1RD0LB_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LG_---1RD_1RE1LF_0LA0RE_1LD0RB_1LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1683_15 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE1LB_0RD---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1683_16 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LC_1RB1LA_1RB0RE_1RB0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1683_17 : ~halts (TM_from_str "1RB0LF_0RC0LB_1RD1LC_1RE1LD_0LA0RE_0LB1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1683_18 : ~halts (TM_from_str "1RB0LF_0RC1LF_0RD1RB_1RE0LG_1LA1RD_1LE0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RF_0LD1LB_1LE0RG_1RA1LD_1RE0RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1683_19 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0RB_1RC1LE_1LA0LB_1LC0LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1683_20 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD---_1RE1RD_1LA0RD_0LA1LE_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD---_1LE1LD_1RA0LD_0RA1RE_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1683_21 : ~halts (TM_from_str "1RB0LF_1LC---_1RF1RD_1LE0RD_0LE0LC_0RG1RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LF1LD_1RE0LD_0RE0RC_0LG1LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1683_22 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC1LD_1LA---_1LA0RB_1LG1RF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1683_23 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RA_1LA0LD_1RC1RG_1RA1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LA_1RA0RD_1LC1LG_1LA1RD_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1683_24 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RB_1LE0RD_0LE0LF_1RA1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LB_1RE0LD_0RE0RF_1LA1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.
