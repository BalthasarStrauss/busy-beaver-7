(* BEC7_1497.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1497) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1497_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1LF1LE_0LC0LE_1LG1LD_0RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1497_01 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LE1LD_0LC0LE_1RF0LG_1RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1497_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LF1LD_0LE---_1LB0LE_1LG0LA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1497_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF1RD_0LE1LD_1LB0LE_1RA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1497_04 : ~halts (TM_from_str "1RB0RA_1RC0RD_1RD---_1LD0LE_1RF1LE_0RD0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=10 d1=01 *)
Lemma bec7_1497_05 : ~halts (TM_from_str "1RB0RA_1RC0RE_0LD0RA_1LA1LD_---1LF_1LG0LF_1LB1RF") c0.
Proof. solve_bec7_vm 1000%N 0%nat G A B [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1497_06 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LE_1RB1LE_1LF1LC_1LG---_1RA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=10 *)
Lemma bec7_1497_07 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RG_1RF1LE_1LD0LE_1RA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LG_1LF1RE_1RD0RE_1LA0RC_1LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=100 *)
Lemma bec7_1497_08 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD---_0LD1LE_1LF0LE_1RA0LG_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LF_0LD---_0RD1RE_1RF0RE_1LA0RG_1RF1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1497_09 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LF1LD_1LE---_0LB0LG_1RB1LG_1LF0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_1497_10 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LA0LD_1LE0RF_1LB1RF_1RG0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1RA0RD_1RE0LF_1RB1LF_1LG0RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1497_11 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_0LE0RD_1LF---_1LG0LF_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1497_12 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LC0LD_1RE1RB_1RD1RG_0RB1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_0RC0RD_1LE1LB_1LD1LG_0LB1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1497_13 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LG_---0RF_1RG0RA_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RG_---0LF_1LG0LA_1LD1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1497_14 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF1RD_1LE0RD_0LE0LC_1RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LF1LD_1RE0LD_0RE0RC_1LG---_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1497_15 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1497_16 : ~halts (TM_from_str "1RB0RC_0LC0LD_0LF1LD_1LE1LB_1LF---_1RG1LE_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1497_17 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1LF_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1RF_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1497_18 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_0RE1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_0LE1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1497_19 : ~halts (TM_from_str "1RB0RC_1LC---_1RF1LD_1RE0LA_0LE1RA_1LG1RD_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF1RD_1LE0RA_0RE1LA_1RG1LD_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1497_20 : ~halts (TM_from_str "1RB0RC_1LC0LA_1LD1RC_0LE0LD_1RE0RF_1LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RA_1RD1LC_0RE0RD_1LE0LF_1RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1497_21 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LD_0LB0RF_1RA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RD_0RB0LF_1LA1LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1497_22 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1RC_1LE1RD_0LF0LE_1RG1LF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_0LD1LC_1RE1LD_0RF0RE_1LG1RF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1497_23 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1497_24 : ~halts (TM_from_str "1RB0RC_1RC0RG_0RD0RA_1LD0LE_1LF0LB_1RA1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
