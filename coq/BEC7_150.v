(* BEC7_150.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 150) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_150_00 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA1LC_1LG---_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA1RC_1RG---_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_150_01 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE0LC_0RF1LE_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE0RC_0LF1RE_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_150_02 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE1LG_0RA1RE_1RA---_0RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE1RG_0LA1LE_1LA---_0LC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_150_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD1LC_0RA0LC_---1RA_1RG0RA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD1RC_0LA0RC_---1LA_1LG0LA_1RD1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_150_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LA0RA_1RG1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RA0LA_1LG1LA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_150_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD---_1LA1RE_1RD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_0LD---_1RA1LE_1LD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_150_06 : ~halts (TM_from_str "1RB0RF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_1RG1LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_1LG1RA_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_150_07 : ~halts (TM_from_str "1RB0RF_1RC0RD_0RD0RB_1RE1LA_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LD_0LD0LB_1LE1RA_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_150_08 : ~halts (TM_from_str "1RB0RF_1RC0RF_0RD0LD_1LB1RE_1RD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_0LD0RD_1RB1LE_1LD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_150_09 : ~halts (TM_from_str "1RB0RF_1RC0RF_0RD1RE_1LB1RD_0LA---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_0LD1LE_1RB1LD_0RA---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_150_10 : ~halts (TM_from_str "1RB0RF_1RC1LG_0RD0RG_1LE---_0LA0LE_1LE1RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RG_0LD0LG_1RE---_0RA0RE_1RE1LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_150_11 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RF_0RA1LE_0LD0LE_0RA0LG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1LF_0LA1RE_0RD0RE_0LA0RG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_150_12 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD0RB_1LA1RE_---1RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD0LB_1RA1LE_---1LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_150_13 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RB_0RA0LE_0LD1LC_0RB1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0LB_0LA0RE_0RD1RC_0LB1LD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_150_14 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LE1RD_1RC---_1LF0LE_1RA0LG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RE1LD_1LC---_1RF0RE_1LA0RG_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_150_15 : ~halts (TM_from_str "1RB0RG_0LC0RB_1RA1LD_0LE1LD_1RA0LF_---1LG_1LE0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_150_16 : ~halts (TM_from_str "1RB0RG_0LC1LC_0LE0LD_1LC1LB_1RF1LE_0RA0RF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_150_17 : ~halts (TM_from_str "1RB0RG_0LC1RG_---1RD_0RE0LD_1LF1RA_1LD1RF_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LG_---1LD_0LE0RD_1RF1LA_1RD1LF_1LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_150_18 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD1RD_0RE1RD_1LF0RA_1LB---_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_0RD1LD_0LE1LD_1RF0LA_1RB---_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_150_19 : ~halts (TM_from_str "1RB0RG_0RC0RB_1RD1LF_1LE1RD_0LF0LE_0RA1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LB_1LD1RF_1RE1LD_0RF0RE_0LA1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_150_20 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LC0LD_1RE1RF_1RA---_1LC0RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LF_0RC0RD_1LE1LF_1LA---_1RC0LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_150_21 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RF_1LE---_0LF0LE_0RA1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LF_1RE---_0RF0RE_0LA1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_150_22 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1RC_0RE0LD_0LC0RF_1LG0RA_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RD1LC_0LE0RD_0RC0LF_1RG0LA_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_150_23 : ~halts (TM_from_str "1RB0RG_1LC0LG_0RD0LC_1LB1RE_1RA1RF_0RA0RD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_0LD0RC_1RB1LE_1LA1LF_0LA0LD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_150_24 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LC0LD_1LE0LD_0RF0LD_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LB_0RC0RD_1RE0RD_0LF0RD_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
