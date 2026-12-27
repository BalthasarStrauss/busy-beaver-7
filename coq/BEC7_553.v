(* BEC7_553.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 553) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_553_00 : ~halts (TM_from_str "1RB1RF_1RC1LB_0LD0RC_1RB0RE_1LF0LE_1LA0LG_---1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_553_01 : ~halts (TM_from_str "1RB1RF_1RC1RD_0LB0RE_1RE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_0RB0LE_1LE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_553_02 : ~halts (TM_from_str "1RB1RG_0LC---_0RE1LD_0LC0LD_1RF0RD_0RG1RC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LE1RD_0RC0RD_1LF0LD_0LG1LC_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_553_03 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RE0RD_1LB1RD_0RF0RA_1LC1RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_1LE0LD_1RB1LD_0LF0LA_1RC1LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_553_04 : ~halts (TM_from_str "1RB1RG_0LC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_553_05 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RA0RD_1LE1RD_0LC0LE_1LC1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LA0LD_1RE1LD_0RC0RE_1RC1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_553_06 : ~halts (TM_from_str "1RB1RG_0LC1RA_---1RD_1LE0RD_0LE1LF_1RA1LC_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LA_---1LD_1RE0LD_0RE1RF_1LA1RC_0LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_553_07 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_0RE0LD_1LC1RF_1LG0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_0LE0RD_1RC1LF_1RG0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_553_08 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LG_1LE1RC_0RF0LE_1LD1RA_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RG_1RE1LC_0LF0RE_1RD1LA_0LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_553_09 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_1LB1LC_0RF1RE_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LE_1RB1RC_0LF1LE_1RD0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_553_10 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RF_1LB0RF_0LB---_1RD1LG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1LF_1RB0LF_0RB---_1LD1RG_0LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_553_11 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1RC_0LE0LD_0RA0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1LC_0RE0RD_0LA0RF_1RE1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_553_12 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_0LD1LA_0RF1LF_---1LB_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_0RD1RA_0LF1RF_---1RB_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_553_13 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RF_0LD1LA_0RF1LC_---1RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LF_0RD1RA_0LF1RC_---1LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_553_14 : ~halts (TM_from_str "1RB1RG_1LB1RC_0RF0RD_0LE---_0LE1LA_1LE1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1LC_0LF0LD_0RE---_0RE1RA_1RE1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_553_15 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF0LD_0LE0LA_0RF0LD_0RB---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF0RD_0RE0RA_0LF0RD_0LB---_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_553_16 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC1LD_0RE1LF_1RF0LF_0LD0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC1RD_0LE1RF_1LF0RF_0RD0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_553_17 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_0LB0RE_1LF0RF_1RA---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_0RB0LE_1RF0LF_1LA---_0RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_553_18 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1RD0RE_1LC1RF_---0RA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1LD0LE_1RC1LF_---0LA_1LE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_553_19 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LC_1LE1RF_1LC1RE_0RG0LD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0LD0RC_1RE1LF_1RC1LE_0LG0RD_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_553_20 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_1LE1RD_0RC0LE_0LE0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_1RE1LD_0LC0RE_0RE0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_553_21 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_1LE0LD_0RF0LD_1LA0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_1RE0RD_0LF0RD_1RA0LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_553_22 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RC_0LD0LE_1RA0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LC_0RD0RE_1LA0RF_1RE1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_553_23 : ~halts (TM_from_str "1RB1RG_1RC1RB_0RD---_1LE0RD_0LE0LF_1RA1LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_0LD---_1RE0LD_0RE0RF_1LA1RF_0RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_553_24 : ~halts (TM_from_str "1RB1RG_1RC1RF_0RD0RF_0LD1LE_---0LA_1LA1RB_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_0LD0LF_0RD1RE_---0RA_1RA1LB_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
