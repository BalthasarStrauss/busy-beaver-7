(* BEC7_426.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 426) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_426_00 : ~halts (TM_from_str "1RB1RA_1RC1RA_1RD1RC_1LE0RC_1RB0LF_0LG1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1LD1LC_1RE0LC_1LB0RF_0RG1RD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_426_01 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_0LF0LE_0LD1LC_0RA---_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_0RF0RE_0RD1RC_0LA---_1LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_426_02 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_1RF0LE_0LD1LC_---1LB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_1LF0RE_0RD1RC_---1RB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_426_03 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_1RF0LE_0LD1LC_---1RG_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_1LF0RE_0RD1RC_---1LG_1LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_426_04 : ~halts (TM_from_str "1RB1RB_0RC---_1LD1RC_1RE1LF_0LE1LF_1RA1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC---_1RD1LC_1LE1RF_0RE1RF_1LA1LG_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_426_05 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD1RG_1LE1RD_1LB0LE_---0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LF_1LD1LG_1RE1LD_1RB0RE_---0RD_0RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_426_06 : ~halts (TM_from_str "1RB1RB_1LC0LB_1LD1LA_1RE---_1RF1LE_0LG0RF_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_426_07 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LF1LD_0LE---_1LB0LE_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_426_08 : ~halts (TM_from_str "1RB1RB_1RC---_0RD0RC_1RE1RD_1LF0LA_0RA1LG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC---_0LD0LC_1LE1LD_1RF0RA_0LA1RG_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G F [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_426_09 : ~halts (TM_from_str "1RB1RB_1RC---_1RD1RA_1RE1RD_1LF0RD_0RA0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC---_1LD1LA_1LE1LD_1RF0LD_0LA0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_426_10 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD---_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD---_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_426_11 : ~halts (TM_from_str "1RB1RC_0LC0RB_0RF1LD_0LE1LD_1RA0LF_0LE1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_426_12 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RC_0LG1RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LC_0RG1LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=001 *)
Lemma bec7_426_13 : ~halts (TM_from_str "1RB1RC_1LC0LE_1LD1RA_0RE0LB_1RF0LD_0RG0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RE_1RD1LA_0LE0RB_1LF0RD_0LG0LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E B [1;1] [0;0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_426_14 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RA1RD_---1LE_1LF1RE_1LC0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_0LA1LD_---1RE_1RF1LE_1RC0RF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_426_15 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_1RE0RG_1RF---_1LB0RF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_1LE0LG_1LF---_1RB0LF_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_426_16 : ~halts (TM_from_str "1RB1RD_1LB0LC_1LD1LG_1RE0LC_1RA0RF_0RE---_0LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_426_17 : ~halts (TM_from_str "1RB1RD_1LC---_1LF1LD_1RE0RD_1RF0RA_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1RF1RD_1LE0LD_1LF0LA_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_426_18 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RC_1LE0RA_1LF1RE_1LG0LF_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD1LC_1RE0LA_1RF1LE_1RG0RF_0LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_426_19 : ~halts (TM_from_str "1RB1RD_1RC0LB_0RD---_1LE0RA_1LF1RE_0RG0LF_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RB_0LD---_1RE0LA_1RF1LE_0LG0RF_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_426_20 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LC0LD_0LF1LE_0RA1LG_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_426_21 : ~halts (TM_from_str "1RB1RD_1RC0RE_1RD0LF_1LE0RE_0RB0LA_1LC1LG_---1LC") c0.
Proof. solve_bec7_vm 1000%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_426_22 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_0RG0LF_---1LD_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_426_23 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LB0LF_---1LG_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_426_24 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LG_1RB0LF_0LD1LD_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
