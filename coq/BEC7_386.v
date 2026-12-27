(* BEC7_386.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 386) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_386_00 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD0LC_1RE0LB_---0RA_0RG0LB_0RC1LD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_386_01 : ~halts (TM_from_str "1RB1RD_1LC1RG_---0LD_0RE0LF_1RA0RB_1RB0LD_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_---0RD_0LE0RF_1LA0LB_1LB0RD_1LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_386_02 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LC0LD_0LF1LE_0RF1LG_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_386_03 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA---_1LE0RD_0LE1LA_1RG0LA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA---_1RE0LD_0RE1RA_1LG0RA_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_386_04 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LG0LF_---1LD_0RB1RB") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_386_05 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LE_0LF0RD_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_386_06 : ~halts (TM_from_str "1RB1RD_1RC1RG_1RD0RF_1LE0RD_0LE0LA_1LA1RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1LD0LF_1RE0LD_0RE0RA_1RA1LF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_386_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LC1LD_0RF0RC_1LA1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0RC1RD_0LF0LC_1RA1LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_386_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_1LE0LD_0RA0RG_0LA---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_1RE0RD_0LA0LG_0RA---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_386_09 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RD_1LA1RD_1LF0RE_0LF1LG_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LD_1RA1LD_1RF0LE_0RF1RG_0LG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_386_10 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RG_0LE---_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_386_11 : ~halts (TM_from_str "1RB1RE_1RC0RC_1RD---_0RE1RC_1LF0RD_0LF0LG_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LC_1LD---_0LE1LC_1RF0LD_0RF0RG_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_386_12 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0RC_0LB1RG_0LF1LF_0LA1LE_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_386_13 : ~halts (TM_from_str "1RB1RE_1RC1RE_1RD0RG_1LB---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_1LD0LG_1RB---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_386_14 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD---_0RB1LE_1LG0LF_0LD0LE_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD---_0LB1RE_1RG0RF_0RD0RE_0LA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_386_15 : ~halts (TM_from_str "1RB1RF_0LC---_1RA0RD_1LE1RD_1LC0LE_1LA0RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LA0LD_1RE1LD_1RC0RE_1RA0LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_386_16 : ~halts (TM_from_str "1RB1RF_0LC---_1RA1RD_1LE0RD_0LE1LC_0RG1RA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LA1LD_1RE0LD_0RE1RC_0LG1LA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_386_17 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LB0RG_0LB1RF_1RC---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RB0LG_0RB1LF_1LC---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_386_18 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1LE---_1RE1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1RE---_1LE1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1010 *)
Lemma bec7_386_19 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD1LE_1LB1LC_1RA0LC_0RG0LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD1RE_1RB1RC_1LA0RC_0LG0RB_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_386_20 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LC1LA_0RE0RG_1LC1RE_1LC0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_0RC1RA_0LE0LG_1RC1LE_1RC0LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_386_21 : ~halts (TM_from_str "1RB1RF_1LC---_1RE0RD_1RE0RB_1RF0RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LE0LD_1LE0LB_1LF0LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_386_22 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_0RD0RB_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_0LD0LB_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_386_23 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_1LD1RD_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_1RD1LD_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_386_24 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC1LD_1RE0LD_0RG1RA_1RB---_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC1RD_1LE0RD_0LG1LA_1LB---_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
