(* BEC7_1830.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1830) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1830_00 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LG1LD_1RC0LE_1LF---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1830_01 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LD_0LF0LC_1LG---_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1830_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE0LG_1LC0LE_1RA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1830_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_0LE0LB_1LC0LG_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1830_04 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RC1LD_0LE1RF_1LB0LE_1RA1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1830_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_0RE1LG_1RF0RG_1RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_0LE1RG_1LF0LG_1LG---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1830_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_0LE0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1830_07 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RG1LD_1RE0LE_---0LB_1LE1RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1830_08 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0LG_0RC1LE_1RE0LF_1RC1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1830_09 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LC_1RG0LE_0LG1LF_0LB0LE_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1830_10 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB0RF_1LE1LD_1RF0LG_---1RA_0LG1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1830_11 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1RG_1LB1LD_1LF0LE_1RA1LE_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1830_12 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD1RF_1LE1RD_0RF0LE_0LD0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1LD1LF_1RE1LD_0LF0RE_0RD0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1830_13 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD1RA_0LE0LB_0LB---_1RG0LD_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1830_14 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD1RD_0RF1LE_1LD0LE_1LG1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD1LD_0LF1RE_1RD0RE_1RG1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1830_15 : ~halts (TM_from_str "1RB0RA_1RC1RB_0LD0RD_1LE1LC_0LF---_1LG0RD_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1830_16 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD0RF_1RA1LE_1LD0LD_1LG1RG_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1830_17 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RC_0RE0LD_1LC1RF_---0RB_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LC_0LE0RD_1RC1LF_---0LB_0LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1830_18 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RF_1LE1RD_0RC0LE_0LD0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LF_1RE1LD_0LC0RE_0RD0LB_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_1830_19 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LD_1LE0LC_1LF1LC_1RF1RB_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1830_20 : ~halts (TM_from_str "1RB0RB_1LA1LC_1LD1RF_1RE0LG_---0RA_1RC0RF_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RA1RC_1RD1LF_1LE0RG_---0LA_1LC0LF_1RA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_1830_21 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LF0LD_0LE0RF_1RC0LD_1RG1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1RF0RD_0RE0LF_1LC0RD_1LG1RB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1830_22 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE1LC_1RG1RF_1RD0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0LE1RC_1LG1LF_1LD0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1830_23 : ~halts (TM_from_str "1RB0RB_1LC1RG_0RD0LC_0LB1RE_1RF---_1LA0RC_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_0LD0RC_0RB1LE_1LF---_1RA0LC_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1830_24 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RG_1RF1LE_0LE0LC_---0LB_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LG_1LF1RE_0RE0RC_---0RB_0LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.
