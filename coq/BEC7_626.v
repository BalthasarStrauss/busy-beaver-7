(* BEC7_626.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 626) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_626_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LC1RD_0LE0RC_0LF1LE_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=01 *)
Lemma bec7_626_01 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RB_0LF1LC_1LG0RB_0LG---_1LA0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat G E B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_626_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0RE1LE_1RF1LE_---1RG_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0LE1RE_1LF1RE_---1LG_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_626_03 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0LE1RF_1LA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0RE1LF_1RA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_626_04 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LD1LB_1LE1RF_1LF---_1LG1RF_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_1RD1RB_1RE1LF_1RF---_1RG1LF_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_626_05 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RG1LD_1LE0LD_0RB1LF_---1LG_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_1LG1RD_1RE0RD_0LB1RF_---1RG_0LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_626_06 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RG_0LD1LE_1RD1LF_1RA1LC_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD0LG_0RD1RE_1LD1RF_1LA1RC_0LC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_626_07 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0RC_0LA1LD_0LE0RF_0LG---_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_626_08 : ~halts (TM_from_str "1RB1RA_1RC1RA_1RD0LG_1LE0RC_1RA0LF_0LE1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1LD0RG_1RE0LC_1LA0RF_0RE1RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_626_09 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_1RF0LE_0LD1LC_---1LA_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_1LF0RE_0RD1RC_---1RA_1LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_626_10 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_0LF1LE_1LF0RG_1RA0LD_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LF_0RF1RE_1RF0LG_1LA0RD_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_626_11 : ~halts (TM_from_str "1RB1RC_0LA0RF_0RD0LC_1LE1RB_1LC1RE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LF_0LD0RC_1RE1LB_1RC1LE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_626_12 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LE0RD_0RC---_0LE1LA_0LG1RF_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1RE0LD_0LC---_0RE1RA_0RG1LF_0LB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_626_13 : ~halts (TM_from_str "1RB1RC_1LC0LD_0LE1LD_0LB0RG_1RF1LE_1RB0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [0;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_626_14 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RE0LD_1LC1LG_1RA0RF_0RE---_0LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_626_15 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LB0LC_---0RA_1RB0LG_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RB0RC_---0LA_1LB0RG_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_626_16 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LB_1RE0RE_0RF1RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RB_1LE0LE_0LF1LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_626_17 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LD_1RE0LG_1RF0RE_1LB1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RD_1LE0RG_1LF0LE_1RB1LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_626_18 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD0LC_0RE1RB_1LF0RG_0RA1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD0RC_0LE1LB_1RF0LG_0LA1LD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_626_19 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_0RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_626_20 : ~halts (TM_from_str "1RB1RD_1RC---_0LA0RC_1LE0LD_1RG0LF_---1LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_626_21 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1RB0LF_---1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_626_22 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_1LC1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_1RC1LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_626_23 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA---_1LE0RD_0LE1LA_0RG1RC_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA---_1RE0LD_0RE1RA_0LG1LC_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_626_24 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA0LG_1LE0RD_0LE1LA_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA0RG_1RE0LD_0RE1RA_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
