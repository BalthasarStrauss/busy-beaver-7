(* BEC7_646.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 646) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_646_00 : ~halts (TM_from_str "1RB---_1LC1RF_1LG0LD_0LE1LC_1LA0RE_1RC1RD_1RE1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_646_01 : ~halts (TM_from_str "1RB---_1LC1RG_1LE1LD_1RC0LB_1RF1LE_1RB0RF_0LD0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_646_02 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RC_0LD0LE_1RF0LF_1LE0RG_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LC_0RD0RE_1LF0RF_1RE0LG_1LG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_646_03 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RC_0RE0LD_1RF1RA_0LF1LG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LC_0LE0RD_1LF1LA_0RF1RG_0RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_646_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1RF0LE_0LD1LC_1RA0RG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_1LF0RE_0RD1RC_1LA0LG_0RA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_646_05 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RB_1LE1LD_1RB0LG_0LA0RF_0LD1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D F C [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_646_06 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LD1LC_0RA1LC_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RD1RC_0LA1RC_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_646_07 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_0RE1LB_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_0LE1RB_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_646_08 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD1RC_1LE1RF_1LA0RA_---1RG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD1LC_1RE1LF_1RA0LA_---1LG_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_646_09 : ~halts (TM_from_str "1RB0LA_0LC1RD_---1LD_0LE0RG_1LF1LF_1LA0LB_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D G [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_646_10 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RB_0LE---_0RF1LA_1RG0RD_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LB_0RE---_0LF1RA_1LG0LD_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_646_11 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RB_0LE---_1RG1LA_1RG0RE_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LB_0RE---_1LG1RA_1LG0LE_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_646_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LG_---1RF_1RB1RD_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RG_---1LF_1LB1LD_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_646_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_0RD1RF_0LF0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_0LD1LF_0RF0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_646_14 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA---_1RB0RF_1RG0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA---_1LB0LF_1LG0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_646_15 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RE_1RB0RF_1RG---_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LE_1LB0LF_1LG---_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_646_16 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LF_1RB1RC_---1RG_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RF_1LB1LC_---1LG_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_646_17 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RF1LD_0RE0LG_1RF1RE_1LG0RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_0LF1RD_0LE0RG_1LF1LE_1RG0LB_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_646_18 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LF0LD_1LE---_1LA1RE_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_646_19 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RE0LD_0LC---_1RB0LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_646_20 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LA_1LE1LD_1RF0LE_0RF0RG_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_646_21 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA1LB_1LE0LE_1RF1LD_---0RG_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D G B [1;0] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_646_22 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD1RE_1LB1LD_1RC0RE_0LF1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_646_23 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_646_24 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD1LE_---1LC_1RF0LE_0RF1RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
