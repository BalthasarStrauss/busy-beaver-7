(* BEC7_1095.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1095) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1095_00 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE0RA_---1RF_1RG1LB_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1LA0RB_1LE0LA_---1LF_1LG1RB_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [0;1] [1;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0101 *)
Lemma bec7_1095_01 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LD---_1LG0LE_0LF1LF_0LD0RD_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_1RD---_1RG0RE_0RF1RF_0RD0LD_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1;0;1] [1;1;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1095_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LD0LE_---1LF_1LG0LF_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1095_03 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1RB0LF_---1LG_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1095_04 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1095_05 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LE0LD_1LF0LB_1RG---_1RC1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1095_06 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0LF_0RF1LE_1RC0LE_0RG1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0RF_0LF1RE_1LC0RE_0LG1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1095_07 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LA1RC_1LE0RD_0LE1LA_0RC0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0RA1LC_1RE0LD_0RE1RA_0LC0LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1095_08 : ~halts (TM_from_str "1RB1RE_0LC---_0LC1LD_1RA1RG_0RF1RF_0LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RC1RD_1LA1LG_0LF1LF_0RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1095_09 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0LE_1LE0LD_0RA1RF_---1LG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0RE_1RE0RD_0LA1LF_---1RG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1095_10 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD1RA_1LA0LD_0RG1RF_1LD1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RB_1RD1LA_1RA0RD_0LG1LF_1RD1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1095_11 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD1RC_1LA0LG_1LF0RE_0LF0RC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD1LC_1RA0RG_1RF0LE_0RF0LC_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1095_12 : ~halts (TM_from_str "1RB1RE_1LC---_0RA1LD_1LE0LG_0RF1RA_1RA1RD_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0LA1RD_1RE0RG_0LF1LA_1LA1LD_0RC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1095_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RD1RC_1LE1RG_1LF---_0LB0LF_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LD1LC_1RE1LG_1RF---_0RB0RF_1LF0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1095_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_0LC1LB_0LG1RF_0RG---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LA0RD_0RC1RB_0RG1LF_0LG---_0RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1095_15 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LC1LD_1RA0RF_0RA1LD_1LC0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RC1RD_1LA0LF_0LA1RD_1RC0LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1095_16 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LB_0LD1RF_1RA---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RB_0RD1LF_1LA---_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1095_17 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA0RG_0RF---_1RA0RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA0LG_0LF---_1LA0LG_1LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1095_18 : ~halts (TM_from_str "1RB1RE_1RC0RE_1RD---_0LB0LE_1LF0RA_1LG1RF_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LE_1LD---_0RB0RE_1RF0LA_1RG1LF_1LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1095_19 : ~halts (TM_from_str "1RB1RE_1RC1RD_0LC0LD_1RF1RE_1LC0RG_1RA---_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_0RC0RD_1LF1LE_1RC0LG_1LA---_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1095_20 : ~halts (TM_from_str "1RB1RF_0LC0RC_1LE1LD_1RB0LD_0RA---_1RA1LG_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1RE1RD_1LB0RD_0LA---_1LA1RG_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1095_21 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RA1RD_1LE0RD_0LE1LC_0RB0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1LA1LD_1RE0LD_0RE1RC_0LB0LB_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=01 d1=10 *)
Lemma bec7_1095_22 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD1RB_1LA1RD_0LB1LE_1RG0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_0LD1LB_1RA1LD_0RB1RE_1LG0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E [0;1] [0;0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1095_23 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LB0RG_0LB1LD_1RC---_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RB0LG_0RB1RD_1LC---_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1095_24 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RB_1RE1RB_1LA---_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LB_1LE1LB_1RA---_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.
