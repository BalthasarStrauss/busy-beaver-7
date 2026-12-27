(* BEC7_354.v — 21 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 354) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_354_00 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD1RB_1LE0LD_0RA0RG_1RG---_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LB_1RD1LB_1RE0RD_0LA0LG_1LG---_0LD1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_354_01 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LC1LD_---0LE_1RA1RG_1LE1RA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_0RC1RD_---0RE_1LA1LG_1RE1LA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_354_02 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RB_0RE0LD_1LC1RA_0RB---_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LB_0LE0RD_1RC1LA_0LB---_0RE1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_354_03 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0LA_1LE0LD_1RA0RF_0RE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0RA_1RE0RD_1LA0LF_0LE0RG_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B D (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_354_04 : ~halts (TM_from_str "1RB1RG_0LB0RC_0RD---_1LE1RC_1LF0LE_0RF1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB0LC_0LD---_1RE1LC_1RF0RE_0LF1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_354_05 : ~halts (TM_from_str "1RB1RG_0LC0LB_0RE1RD_1LB1RD_1RC0RF_1RA1RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_0LE1LD_1RB1LD_1LC0LF_1LA1LE_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_354_06 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RE0RD_1LB1RD_1RF1LA_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_1LE0LD_1RB1LD_1LF1RA_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_354_07 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RA1RD_1LE0RD_0LE0LC_1LC1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LA1LD_1RE0LD_0RE0RC_1RC1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_354_08 : ~halts (TM_from_str "1RB1RG_0LC1LF_0LE0LD_1LB---_1LF1LE_1RA1LC_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_354_09 : ~halts (TM_from_str "1RB1RG_0LC1LF_0RE1LD_1LC0LD_1LG0RB_1LB---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RF_0LE1RD_1RC0RD_1RG0LB_1RB---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_354_10 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_1LB1LE_0RF1RE_1LD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LE_1RB1RE_0LF1LE_1RD0LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_354_11 : ~halts (TM_from_str "1RB1RG_0RC0RB_1RD0RA_1LE1RD_0LF0LE_0RA1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LB_1LD0LA_1RE1LD_0RF0RE_0LA1RD_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_354_12 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD0RA_1LE1RC_1LB0LE_---0LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1LD0LA_1RE1LC_1RB0RE_---0RG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_354_13 : ~halts (TM_from_str "1RB1RG_1LC0LB_0LE1LD_1LB0RC_1RF0LE_0RF0RA_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_354_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_0LF---_1RA0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_0RF---_1LA0LG_0RF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_354_15 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_0LF---_1RA1RB_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_0RF---_1LA1LB_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_354_16 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0LC1LB_1RD---_1RB1RA_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_0RC1RB_1LD---_1LB1LA_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_354_17 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RB0LD_0LE1LB_1RA0LD_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LB0RD_0RE1RB_1LA0RD_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_354_18 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_1RE0RB_---1RF_0RG1LA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_1LE0LB_---1LF_0LG1RA_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_354_19 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD1RC_1LE1RA_1LF0RF_0RD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_1LD1LC_1RE1LA_1RF0LF_0LD0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_354_20 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
