(* BEC7_405.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 405) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_405_00 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD0LG_1RB1LE_1LD0LC_1RA0RB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_405_01 : ~halts (TM_from_str "1RB1RC_0LC1RF_---1LD_1LE0LG_1RB0RA_0RF0RA_1RB0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_405_02 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_0RA1RE_1LF1RE_0LD0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_0LA1LE_1RF1LE_0RD0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_405_03 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_1LE1RG_1LF1RE_0RD0LF_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_1RE1LG_1RF1LE_0LD0RF_0RF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_405_04 : ~halts (TM_from_str "1RB1RC_1LC---_1LF0RD_1LE0RE_1RF0LE_0RG1RF_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1RF0LD_1RE0LE_1LF0RE_0LG1LF_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_405_05 : ~halts (TM_from_str "1RB1RC_1RC1LF_1RD0RC_0LE1RE_---1LA_1LB1LG_0RG0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_405_06 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_1RE0RG_1RF---_1LB0RF_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_1LE0LG_1LF---_1RB0LF_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_405_07 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD0RB_1LE0RG_1RA0RB_1LG---_0LA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_405_08 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RC_1RD1RE_1LF0RE_0LF0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LC_1LD1LE_1RF0LE_0RF0RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_405_09 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0RD_0RE0LE_1RF0RG_1LB1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0LD_0LE0RE_1LF0LG_1RB1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_405_10 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_1LE1LG_0RF1RF_---0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_1RE1RG_0LF1LF_---0LA_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_405_11 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LE_1LE0RA_1LF1RE_0LG0LF_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD0RE_1RE0LA_1RF1LE_0RG0RF_0LB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_405_12 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1LG_1LE0RC_0LE1LF_1RA0LA_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD1RG_1RE0LC_0RE1RF_1LA0RA_0RG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_405_13 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RG_1RF0LE_0LD1LC_1LC1RA_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RD0LG_1LF0RE_0RD1RC_1RC1LA_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_405_14 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LE1LF_---0LD_1RG1LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_405_15 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1RE0LF_0LF0LG_1RA1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_405_16 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LG_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_405_17 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA1RC_0LE0RG_1LF0RE_0LF0LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA1LC_0RE0LG_1RF0LE_0RF0RA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_405_18 : ~halts (TM_from_str "1RB1RE_0RC1LG_0RD0LC_0LE1RF_1LC1RE_0RG---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RG_0LD0RC_0RE1LF_1RC1LE_0LG---_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_405_19 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_1RC---_1LF0RE_0LF1LG_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_1LC---_1RF0LE_0RF1RG_0LG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_405_20 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD1RA_1LA0LD_1LD1RE_0RG1RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD1LA_1RA0RD_1RD1LE_0LG1LE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_405_21 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF0RD_---1RG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF0LD_---1LG_0RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_405_22 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF1RG_0LC1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF1LG_0RC1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_405_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1RC_0LE0LD_0RF1RC_1RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1LC_0RE0RD_0LF1LC_1LG1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_405_24 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RD0LC_0LE1RF_1LB---_1RA0RG_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0LD0RC_0RE1LF_1RB---_1LA0LG_0LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
