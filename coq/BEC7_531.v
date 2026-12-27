(* BEC7_531.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 531) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_531_00 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD0RB_0LD1LE_1RF0LA_1RG1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD0LB_0RD1RE_1LF0RA_1LG1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_531_01 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LE1LD_1RA1RE_1LB0LF_---0LC_1RA0RG") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E G (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_531_02 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1LE_0LG1RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1RE_0RG1LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_531_03 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_531_04 : ~halts (TM_from_str "1RB1RC_1LC1LA_1RE0LD_1LC1LG_1RA0RF_0RE---_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_531_05 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RD1RA_1LE0RD_0LE0LF_1RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_1LD1LA_1RE0LD_0RE0RF_1LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_531_06 : ~halts (TM_from_str "1RB1RC_1RC1LE_1LD0RG_---0LE_1LB0LF_1LB1LC_1RA0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E G C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_531_07 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1RE0RG_0RF---_1LB0RF_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1LE0LG_0LF---_1RB0LF_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_531_08 : ~halts (TM_from_str "1RB1RD_0RC1RF_0RD---_1LE0RC_0RA1LA_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_0LD---_1RE0LC_0LA1RA_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_531_09 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RC1RA_1LE---_0LG0LF_1LB1LE_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_531_10 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RF1RD_1LE0RD_0LE1LA_---1RG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LC_0LF1LD_1RE0LD_0RE1RA_---1LG_0RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_531_11 : ~halts (TM_from_str "1RB1RD_1RC---_0LA0RC_1RE0LG_0LF1LG_0RB0LE_1LE0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_531_12 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LA0RG_1LF0RE_0RD---_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LD_1RA0LG_1RF0LE_0LD---_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=0 d1=1 *)
Lemma bec7_531_13 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA0RG_1LE0RD_0LE1LA_0RC1LE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA0LG_1RE0LD_0RE1RA_0LC1RE_---1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_531_14 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RD1LB_0RA---_1LB0RE_1LG0LF_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_531_15 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LG1LA_0LG1RA_---0RF_1RC0RF_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RG1RA_0RG1LA_---0LF_1LC0LF_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_531_16 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1RA0RF_1LD1RA_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_---0RD_1LA0LF_1RD1LA_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_531_17 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD1LB_1LA0RD_1LF1LB_1RG0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_531_18 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LG_0RF---_1RD1RE_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RG_0LF---_1LD1LE_0RF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_531_19 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RG_1LA1RD_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LG_1RA1LD_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_531_20 : ~halts (TM_from_str "1RB1RE_1RC1RE_1RD0RG_1LB---_1LF0RE_0LF0LA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_1LD0LG_1RB---_1RF0LE_0RF0RA_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_531_21 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0RG_0RE1LB_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD0LG_0LE1RB_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_531_22 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RA1LA_0RE---_1LC1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LD_1LA1RA_0LE---_1RC1LE_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_531_23 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RA1RD_1LE0RD_0LE1LC_0RB1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1LA1LD_1RE0LD_0RE1RC_0LB1LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_531_24 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RC_0LD0LE_1RA1LE_1LA0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LC_0RD0RE_1LA1RE_1RA0LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
