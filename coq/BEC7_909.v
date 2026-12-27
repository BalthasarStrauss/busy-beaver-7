(* BEC7_909.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 909) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_909_00 : ~halts (TM_from_str "1RB0LA_1RC1RA_1LD0RG_0LF0RE_---0LF_1LA1RG_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LA_1RD0LG_0RF0LE_---0RF_1RA1LG_0LC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_909_01 : ~halts (TM_from_str "1RB0LB_0RC1RB_0LD1LD_1RE0LD_1LC0RF_0RG0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LB_0RD1RD_1LE0RD_1RC0LF_0LG0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_909_02 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RF1LD_0LE0RD_1RF1LA_1RD1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_909_03 : ~halts (TM_from_str "1RB0LB_1RC0LB_1RD0RC_1LE0RG_0LA1LF_0LD1LE_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_909_04 : ~halts (TM_from_str "1RB0LB_1RC0LG_0RD1LB_1LE1RF_1RD1RC_0RE---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RG_0LD1RB_1RE1LF_1LD1LC_0LE---_0RA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_909_05 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RA_1RB0LE_1LC0LE_0RB0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LA_1LB0RE_1RC0RE_0LB0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_909_06 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RC_0RE1LF_1LB0RD_0LG---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_909_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LB_1LE1RC_0RF0LE_1LD1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD1RB_1RE1LC_0LF0RE_1RD1LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_909_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_1RE1RG_1RB1RF_1RB1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RB_1LE1LG_1LB1LF_1LB1LD_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_909_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LC_1LB---_1RB0RF_0RC0RG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RC_1RB---_1LB0LF_0LC0LG_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_909_10 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LA0RD_1LE0LF_1LF---_1LA0RG_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RA0LD_1RE0RF_1RF---_1RA0LG_1LF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_909_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RG_1LA1LE_0LE1LA_0RB1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD0LG_1RA1RE_0RE1RA_0LB1LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_909_12 : ~halts (TM_from_str "1RB0LC_1RC1LB_0RD0RC_1LE1RC_0LF---_1LA1LG_0LE0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_909_13 : ~halts (TM_from_str "1RB0LD_1LC---_1RE0LD_1LC1LD_0LF0RF_1RG1RC_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LE0RD_1RC1RD_0RF0LF_1LG1LC_1LA0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat F D (@nil Sym) (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_909_14 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_0LB1RE_1RF0RB_1LE0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_0RB1LE_1LF0LB_1RE0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_909_15 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_1LB1LE_1LF---_1LB1LD_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_909_16 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1RG_1LE0RF_1LF0LE_0LB0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD1LG_1RE0LF_1RF0RE_0RB0RE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_909_17 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1RF_1LE0RD_0LB1LE_1LG0LC_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_909_18 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LG1RF_1RB---_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RG1LF_1LB---_0RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_909_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_0LG1RF_1RB---_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_0RG1LF_1LB---_0LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_909_20 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC0LF_1RG1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC0RF_1LG1LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_909_21 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_0LG---_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_0RG---_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_909_22 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LF1LC_1RC1RA_---1RG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RF1RC_1LC1LA_---1LG_1RF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_909_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1LC_1RF1RA_1LA0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RG1RC_1LF1LA_1RA0LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_909_24 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA---_0LA1LE_1LA0RG_1RG1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA---_0RA1RE_1RA0LG_1LG1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D E [1] [1] [0;1] [0;1] 5000%N. Qed.
