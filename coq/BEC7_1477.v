(* BEC7_1477.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1477) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1477_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0LC_1RG1RF_0RA---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RC_1LG1LF_0LA---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1477_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0RF_1RA1RF_0RA0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0LF_1LA1LF_0LA0LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1477_02 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1RE_0LF1LC_0RG0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1LE_0RF1RC_0LG0LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1477_03 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LG_1LA1RD_1LF1RE_0LA0LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0RG_1RA1LD_1RF1LE_0RA0RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1477_04 : ~halts (TM_from_str "1RB0RE_1RC0LB_0LD0RC_0RF1LE_1LF1LA_1RG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1477_05 : ~halts (TM_from_str "1RB0RE_1RC0RD_0RD---_1RE0RB_1LF1RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LD_0LD---_1LE0LB_1RF1LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1477_06 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0RB_1LA---_1LF1RE_0LA0LF_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD0LB_1RA---_1RF1LE_0RA0RF_0RC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1477_07 : ~halts (TM_from_str "1RB0RE_1RC1RF_1RD0RG_0RE---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LF_1LD0LG_0LE---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1477_08 : ~halts (TM_from_str "1RB0RF_0LC0LB_1RE0RD_1LB1RD_1RA0RG_1LC1RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RB_1LE0LD_1RB1LD_1LA0LG_1RC1LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1477_09 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LE1LD_1LE1LG_1RA0LC_0RB0RG_0LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1477_10 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD---_1RE0LB_0RA1LB_0RG1RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD---_1LE0RB_0LA1RB_0LG1LF_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1477_11 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1LD1RE_---1LC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1RD1LE_---1RC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1477_12 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE0RG_0LA0LE_1LE1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE0LG_0RA0RE_1RE1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1477_13 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RC_1LB1RA_1LB0LE_1RC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD1LC_1RB1LA_1RB0RE_1LC0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1477_14 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE1LC_0LD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE1RC_0RD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1477_15 : ~halts (TM_from_str "1RB0RF_1LB1RC_0LC0LD_1RE1LD_---1RA_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1LC_0RC0RD_1LE1RD_---1LA_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1477_16 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0LC_1RE0RD_0RG1RB_---1LB_0LF1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1477_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LC_1RE0LB_0RF---_1RG0RA_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD0RC_1LE0RB_0LF---_1LG0LA_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1477_18 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1LE0LC_0RA0LG_1RA1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1RE0RC_0LA0RG_1LA1LE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1477_19 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LC0RA_---1RG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RC0LA_---1LG_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1477_20 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_1LA0LD_0RA0RB_0RG0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_1RA0RD_0LA0LB_0LG0RC_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1477_21 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RA0LD_1LE0LG_1RA---_1RA0RC_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0LA0RD_1RE0RG_1LA---_1LA0LC_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1477_22 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1RE_1LE0RC_0LE1RF_0LG1RC_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD1LE_1RE0LC_0RE1LF_0RG1LC_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1477_23 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_1LA1LE_0RC1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LE_1RA1RE_0LC1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_1477_24 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RA_1LE1RA_1LF0LE_1RC1LG_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LA_1RE1LA_1RF0RE_1LC1RG_0RF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.
