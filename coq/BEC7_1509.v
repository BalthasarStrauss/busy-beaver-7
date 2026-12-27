(* BEC7_1509.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1509) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1509_00 : ~halts (TM_from_str "1RB1RE_0RC1RD_1RD---_1LB0RE_1LF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1LD---_1RB0LE_1RF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1509_01 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA1LD_0LE---_0RB1LE_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1509_02 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1RA1RF_1LD1RA_1LG0RF_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_---0RD_1LA1LF_1RD1LA_1RG0LF_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1509_03 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1RC_1LE0RC_1RG0LF_0LE1LD_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD1LC_1RE0LC_1LG0RF_0RE1RD_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1509_04 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RG_1LF0LA_0LF---_0LF0LB_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LG_1RF0RA_0RF---_0RF0RB_0LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_1509_05 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RB_1LE---_1RG0LF_1LE1LF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0LB_1RE---_1LG0RF_1RE1RF_0RA0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat G E (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1509_06 : ~halts (TM_from_str "1RB1RE_1RC1RA_0LD---_1LA1LD_0LF1LF_1RG0LE_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1509_07 : ~halts (TM_from_str "1RB1RE_1RC1RE_1RD0RG_0RE---_1LF0RE_0LF0LA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_1LD0LG_0LE---_1RF0LE_0RF0RA_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1509_08 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_1LC0RG_1RA0LE_0RD1RA_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1RE1RD_1RC0LG_1LA0RE_0LD1LA_1RE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1509_09 : ~halts (TM_from_str "1RB1RF_0LC0RB_0RE0LD_0LE1LD_1RA1LE_0RG1LC_---0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D B A [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1509_10 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RG1LD_1RB0LD_1RF---_1RA1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LG1RD_1LB0RD_1LF---_1LA1LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1509_11 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RA1RD_1LE0RD_0LE1LC_0RB1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_1LA1LD_1RE0LD_0RE1RC_0LB1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1509_12 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RC_0LD1LE_1RA1RC_0RG1RC_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LC_0RD1RE_1LA1LC_0LG1LC_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1509_13 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RC_0LE0LD_0RA1LF_1LE0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD1LC_0RE0RD_0LA1RF_1RE0LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1509_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0LE1RG_0LE0LA_1LE0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0RE1LG_0RE0RA_1RE0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1509_15 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LE0RE_1RB0LE_1RB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1RE0LE_1LB0RE_1LB0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_1509_16 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0LD_0LB0LC_0LF1LC_1RG0LE_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E G G [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1509_17 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA1RD_1LE0RD_0LE0LC_---1RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA1LD_1RE0LD_0RE0RC_---1LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1509_18 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RG0LD_0LE1LB_1LF0LD_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LG0RD_0RE1RB_1RF0RD_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1509_19 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_0LE---_1RE0RF_0RB0RG_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0RD0RC_0RE---_1LE0LF_0LB0LG_1RD1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1509_20 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_0LB1RE_1RF---_1LG0RG_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_0RB1LE_1LF---_1RG0LG_0LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1509_21 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_0RE0LC_0RA1RE_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_0LE0RC_0LA1LE_0RF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1509_22 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1RE0RF_1RA1RF_0RD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1509_23 : ~halts (TM_from_str "1RB1RF_1LC1RC_0RD0LD_1LE1RG_0RA0LE_1RG---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LC_0LD0RD_1RE1LG_0LA0RE_1LG---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1509_24 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_0LC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_0RC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.
