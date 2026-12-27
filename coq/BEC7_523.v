(* BEC7_523.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 523) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_523_00 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE---_0LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE---_0RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_523_01 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE1RC_1RC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE1LC_1LC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=010 *)
Lemma bec7_523_02 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD0LB_0LE1LB_0RF---_1RA0RF_0LC0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_523_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0RB0LC_1LD1RG_0RA0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_0LB0RC_1RD1LG_0LA0LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_523_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB0LC_1RB0RE_0LC0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB0RC_1LB0LE_0RC0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_523_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RE0LD_1RA0LC_1LA1RG_0RE1RD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LE0RD_1LA0RC_1RA1LG_0LE1LD_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_523_06 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_1RE1RB_1LA---_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_1LE1LB_1RA---_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_523_07 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1LE0RG_0RA0LD_1RA1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1RE0LG_0LA0RD_1LA1LE_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=001 *)
Lemma bec7_523_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RA0LD_1LE0LG_1RA---_1RA0RC_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0LA0RD_1RE0RG_1LA---_1LA0LC_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E G G [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_523_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE0LD_0LB0LD_1RA0RA_0RE1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE0RD_0RB0RD_1LA0LA_0LE1RG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_523_10 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LD_1LE0LE_1RA1LC_1LG0RF_1RG1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_523_11 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_---1LE_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LE_---1RE_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_523_12 : ~halts (TM_from_str "1RB0RF_1RC0RE_0RD0LA_1LA1RD_1LB---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LE_0LD0RA_1RA1LD_1RB---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_523_13 : ~halts (TM_from_str "1RB0RF_1RC1LB_0LD0RC_0RB1LE_0LF1LB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_523_14 : ~halts (TM_from_str "1RB0RF_1RC1RF_1RD0LC_0RE---_1RF1LG_1LG0RA_1LE0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_523_15 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RA0RD_1LE1RD_0LC0LE_1LC1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_1LA0LD_1RE1LD_0RC0RE_1RC1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_523_16 : ~halts (TM_from_str "1RB0RG_0LC1RG_1LG1LD_1LE---_0LF0LE_1RG1LE_0RA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A B [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_523_17 : ~halts (TM_from_str "1RB0RG_0RC1LD_0LC0LD_1RE1RF_1RA---_1LC0RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RD_0RC0RD_1LE1LF_1LA---_1RC0LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_523_18 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD---_1LB0RF_0LB0LE_0RA1LF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1LD---_1RB0LF_0RB0RE_0LA1RF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_523_19 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RA_1RF0LE_0RC0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LA_1LF0RE_0LC0RD_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_523_20 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_1LE0LF_1RB0LE_1RB1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LF_1RE0RF_1LB0RE_1LB1LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_523_21 : ~halts (TM_from_str "1RB0RG_1LC0LA_0RC1RD_0RA1RE_1LF1RE_1LC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0LC1LD_0LA1LE_1RF1LE_1RC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_523_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB1RE_1LA1RF_0RA1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB1LE_1RA1LF_0LA1LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_523_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_1LC0LC_1LD1RF_1RA0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE0RD_1RC0RC_1RD1LF_1LA0LB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_523_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1RE1LE_1LF1LD_1RA0RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1LE1RE_1RF1RD_1LA0LD_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
