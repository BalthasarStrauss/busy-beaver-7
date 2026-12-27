(* BEC7_482.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 482) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_482_00 : ~halts (TM_from_str "1RB1RF_0RC1LB_1RD1RE_0LB0LD_0RF---_1LG0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RB_1LD1LE_0RB0RD_0LF---_1RG0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_482_01 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1LB1RE_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1RB1LE_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_482_02 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RE_1RE---_0RF1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LE_1LE---_0LF1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_482_03 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LE0RA_1RB0LE_1RB0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1RE0LA_1LB0RE_1LB0LD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_482_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_0LD1RF_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_0RD1LF_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_482_05 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LD1LC_1RA1LE_1LG0LA_1LF0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_482_06 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LC1LD_1RD1RE_0RA0LA_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0RC1RD_1LD1LE_0LA0RA_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_482_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_0RD0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_0LD0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_482_08 : ~halts (TM_from_str "1RB1RF_1RC---_0RD1LD_1LE0LC_0LF0LC_1RG0LE_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_482_09 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1RC_1LA0RG_0LB1LF_---1LB_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD1LC_1RA0LG_0RB1RF_---1RB_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_482_10 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0RE_0LC---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD0LE_0RC---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_482_11 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0LD_1RE1LC_1RA0RE_1RA1LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_482_12 : ~halts (TM_from_str "1RB1RG_0LC---_0RD0LC_1LE1RF_1LC1RE_1LC0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LD0RC_1RE1LF_1RC1LE_1RC0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_482_13 : ~halts (TM_from_str "1RB1RG_0RC---_0LD1RD_0RE0LC_1LF0RA_1LD0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0RD1LD_0LE0RC_1RF0LA_1RD0LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_482_14 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_1LB1RD_---0RF_1RC0RA_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LE_1RB1LD_---0LF_1LC0LA_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1101 *)
Lemma bec7_482_15 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD0RA_1RE0LE_0RA1RC_0LD1LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD0LA_1LE0RE_0LA1LC_0RD1RF_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_482_16 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RC_0LE0LD_1RA0RC_---1RG_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LC_0RE0RD_1LA0LC_---1LG_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_482_17 : ~halts (TM_from_str "1RB1RG_0RC1RA_0LD1RA_0LE0RB_1LB1LF_0LD0LE_1LF---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D B (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_482_18 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RB_1LE0LE_1LF0LD_0RB0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LB_1RE0RE_1RF0RD_0LB0LA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_482_19 : ~halts (TM_from_str "1RB1RG_0RC1RE_0LD0RD_0LD1LA_0RF---_0LA1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_0RD0LD_0RD1RA_0LF---_0RA1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_482_20 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD0RA_0LB1RC_1LF0LE_1LB0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1LD0LA_0RB1LC_1RF0RE_1RB0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_482_21 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD0RA_1LE1RC_1LB0LE_1LE0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1LD0LA_1RE1LC_1RB0RE_1RE0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_482_22 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE0LB_1RF0RA_1LD0LE_1RE---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_482_23 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_0LA0RC_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_0RA0LC_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_482_24 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1LB_1RB0RB_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RC1RB_1LB0LB_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
