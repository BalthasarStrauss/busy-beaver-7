(* BEC7_904.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 904) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_904_00 : ~halts (TM_from_str "1RB1RD_0RC1RD_1LA1RF_1LE0RD_0LE0LA_0RG1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LD_1RA1LF_1RE0LD_0RE0RA_0LG1LC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_904_01 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LG0LD_0LE1LD_1RF1LE_0RB0RF_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_904_02 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LA1RC_1LE0RD_0LE1LA_0RC0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_0RA1LC_1RE0LD_0RE1RA_0LC0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_904_03 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RC_1LE0LD_0LB0LF_1LG1LD_0RC---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_904_04 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE---_1LA0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_904_05 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF0RG_1LC1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF0LG_1RC1LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_904_06 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RD_---1RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LD_---1LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_904_07 : ~halts (TM_from_str "1RB1RD_1RC1RG_1RD0RF_1LE0RD_0LE0LA_1LA1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1LD0LF_1RE0LD_0RE0RA_1RA1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_904_08 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1LE_1LB1RD_0RA0RF_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RB_1RD1RE_1RB1LD_0LA0LF_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_904_09 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA1RC_1LE0RG_1LF0RE_0LF0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA1LC_1RE0LG_1RF0LE_0RF0RA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_904_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_0LC1LB_1RB1RF_0LD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_0RC1RB_1LB1LF_0RD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_904_11 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LC1LD_1RA1LD_0RG1RB_0RB1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0RC1RD_1LA1RD_0LG1LB_0LB1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_904_12 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA0RE_0RF0LF_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA0LE_0LF0RF_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_904_13 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LC1LD_1RA0RF_0RG1LF_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_0RC1RD_1LA0LF_0LG1RF_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_904_14 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RG_0RE1RG_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LG_0LE1LG_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_904_15 : ~halts (TM_from_str "1RB1RE_1RC0RF_1RD0RG_1LE1LD_1RF0LD_0LA0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1LD0LG_1RE1RD_1LF0RD_0RA0LA_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_904_16 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB0RG_0RE1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB0LG_0LE1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_904_17 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_0LD1LA_1LD0RE_0RC1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_0RD1RA_1RD0LE_0LC1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_904_18 : ~halts (TM_from_str "1RB1RF_0LB1RC_0RD---_1LE1RD_1RF1LA_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB1LC_0LD---_1RE1LD_1LF1RA_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_904_19 : ~halts (TM_from_str "1RB1RF_0LC0RB_1LA1LD_0LE1LF_0RA1LC_1RE0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_904_20 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG1LD_0LE0LD_0RF1LD_1RA1RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_0LG1RD_0RE0RD_0LF1RD_1LA1LC_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_904_21 : ~halts (TM_from_str "1RB1RF_0LC1LD_1LA0LB_1LC0RE_1RD1RE_1RG1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RD_1RA0RB_1RC0LE_1LD1LE_1LG1LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_904_22 : ~halts (TM_from_str "1RB1RF_0RC---_0RD1LG_1LE1LF_1LF0LE_0RG1RA_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0LD1RG_1RE1RF_1RF0RE_0LG1LA_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_904_23 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0LC_1RE0RB_1LF0RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1LD0RC_1LE0LB_1RF0LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_904_24 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LC_1RE1LD_0LA0RE_0LB1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
