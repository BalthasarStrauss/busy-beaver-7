(* BEC7_1518.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1518) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1518_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_0RE0RB_1RF---_1RG1LC_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_0LE0LB_1LF---_1LG1RC_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1518_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_0RE0RB_1RF---_1RG1LC_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_0LE0LB_1LF---_1LG1RC_0LE1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C D [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1518_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE1LF_1RF1LG_1LA0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE1RF_1LF1RG_1RA0LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1518_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_1RC0LE_1LC0LE_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1518_04 : ~halts (TM_from_str "1RB0RA_1LC1RB_0RC1LD_0LE0LG_1LF0RB_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1518_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1LD_0LE0RA_1LB0LE_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=001 *)
Lemma bec7_1518_06 : ~halts (TM_from_str "1RB0RA_1RC0LD_1RD1LE_0LC0RA_1LF0LB_1LC1LG_1LD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1518_07 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1RF_1LE1RD_0RF0LE_0LD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1LF_1RE1LD_0LF0RE_0RD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1518_08 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB0RA_1LF1LE_1RF---_1LG0LF_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1518_09 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD1RG_0RF1LE_1LD0LE_1LA0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD1LG_0LF1RE_1RD0RE_1RA0LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1518_10 : ~halts (TM_from_str "1RB0RB_0RC1LG_1RD0LF_1LE1RD_0LF0LE_0RA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RG_1LD0RF_1RE1LD_0RF0RE_0LA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1518_11 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_0LB1RE_1RF0RG_0LE0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0LD0RC_0RB1LE_1LF0LG_0RE0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1518_12 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LE1LF_0RB---_1RG0LD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RE1RF_0LB---_1LG0RD_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1518_13 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RD_0RG1LE_0LE0LF_1LD1LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LD_0LG1RE_0RE0RF_1RD1RG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1518_14 : ~halts (TM_from_str "1RB0RC_0LC1LE_1LD1RC_1LA0LD_---1RF_0LA1RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RE_1RD1LC_1RA0RD_---1LF_0RA1LG_0LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1518_15 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1LG_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1RG_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1518_16 : ~halts (TM_from_str "1RB0RC_0RC0LC_0LD0RA_1RC1LE_0LF1LD_1RD1LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1518_17 : ~halts (TM_from_str "1RB0RC_1LC---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1518_18 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE1RD_0RB1RC_0RA0LF_1LC0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE1LD_0LB1LC_0LA0RF_1RC0RE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1518_19 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RF1RD_1LE0RD_0LE0LB_1RA1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LG_0LF1LD_1RE0LD_0RE0RB_1LA1LC_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1518_20 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_---1LC_1LB0RG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1518_21 : ~halts (TM_from_str "1RB0RD_0RC0LB_0LD1RE_1LB1RF_1LD---_1RD1RG_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_0RD1LE_1RB1LF_1RD---_1LD1LG_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1518_22 : ~halts (TM_from_str "1RB0RD_0RC1RB_1RD1RF_1LE1RD_1LA0LE_---1LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1LD1LF_1RE1LD_1RA0RE_---1RG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1518_23 : ~halts (TM_from_str "1RB0RD_0RC1RD_0RD---_1RE0RA_1LF0RD_0RB1LG_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LD_0LD---_1LE0LA_1RF0LD_0LB1RG_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1518_24 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RD0LC_1LB1RE_1RA1RF_0RA1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0LD0RC_1RB1LE_1LA1LF_0LA1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
