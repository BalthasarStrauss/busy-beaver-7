(* BEC7_1390.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1390) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1390_00 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1RE1LD_0LF0RE_0RD0LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1390_01 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LD_0RE0LC_1LF1RD_1RG1RE_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RD_0LE0RC_1RF1LD_1LG1LE_0RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1390_02 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_1LE0LC_0RF1LD_1RB1RG_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_1RE0RC_0LF1RD_1LB1LG_1LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1390_03 : ~halts (TM_from_str "1RB---_1LC1RC_0LF0RD_1LA1LE_0LB0LE_1LD0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0RF0LD_1RA1RE_0RB0RE_1RD0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1390_04 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LC_1LE1LF_1LC0RA_1RB0RG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LD0RC_1RE1RF_1RC0LA_1LB0LG_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_1390_05 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1RE0RG_0RB0RF_1RD1LA_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_1LE0LG_0LB0LF_1LD1RA_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1390_06 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_1LE1RD_1RF0LE_0LG0RA_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_1RE1LD_1LF0RE_0RG0LA_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1390_07 : ~halts (TM_from_str "1RB---_1RC0LB_0LD1LF_0LA1LE_0LA0LB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=3 qL=- d1=111 *)
Lemma bec7_1390_08 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RA_1RE1RB_1LB0LF_1RA1LG_0RB1LD") c0.
Proof. solve_becpos7_vm 1000%N 3%nat G C (@nil Sym) (@nil Sym) [1;1;0] [1;1;1] [1;0;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1390_09 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RC_1LE0LE_1LA1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=001 *)
Lemma bec7_1390_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RA_1LG0LE_1LD0LF_0LD1RC_1RB1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1390_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LG_0RA0LE_1RA1LF_0LD0LE_1RF1LC") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F B (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1390_12 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LG0LG_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1390_13 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB0LE_1RF0LC_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1390_14 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RF_0RA1LE_0LD0LE_1LC0RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LF_0LA1RE_0RD0RE_1RC0LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1390_15 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RD_0RF1LE_0LD0LE_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0RD1LD_0LF1RE_0RD0RE_1LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1390_16 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1RE1RF_1RB1RD_1LD0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1LE1LF_1LB1LD_1RD0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_1390_17 : ~halts (TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA0LE_0RF---_1RG0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LA_0RD1LE_1RA0RE_0LF---_1LG0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1390_18 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RD_1LA0LE_1RF0RA_1RG---_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LD_1RA0RE_1LF0LA_1LG---_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1390_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1LB0LF_0RG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1RB0RF_0LG1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1390_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_---1RF_1LG0RD_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_---1LF_1RG0LD_1LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1390_21 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA---_0LD1LB_0RE1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LE_1RA---_0RD1RB_0LE1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1390_22 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD0LE_1LA1LB_1RF0RD_1LG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD0RE_1RA1RB_1LF0LD_1RG---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1390_23 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD0LG_0RB1RE_1RF1RE_1LG0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD0RG_0LB1LE_1LF1LE_1RG0LD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1390_24 : ~halts (TM_from_str "1RB0LA_1LC0LA_---1LD_1LE1LF_1RF0RG_1LB1RE_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RA_---1RD_1RE1RF_1LF0LG_1RB1LE_0LF1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
