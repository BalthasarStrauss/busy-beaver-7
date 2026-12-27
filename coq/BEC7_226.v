(* BEC7_226.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 226) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_226_00 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB1LD_1RG1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LB_1RE0RD_1RB1RD_1LG1RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_226_01 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0RD_---0RE_1RF1LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0LD_---0LE_1LF1RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_226_02 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RB_0RA0LE_0LD1LC_1LA1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LB_0LA0RE_0RD1RC_1RA1LD_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_226_03 : ~halts (TM_from_str "1RB0RF_1RC1RE_0RD0RD_1LA1RD_1LA---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_0LD0LD_1RA1LD_1RA---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_226_04 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LC_0RE1RA_1RE1RF_1LB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RC_0LE1LA_1LE1LF_1RB0LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_226_05 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RC_1LE0LD_1RA0RF_1RC0LB_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LC_1RE0RD_1LA0LF_1LC0RB_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_226_06 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD0RA_1LE1RD_0LF0LE_0RA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1LD0LA_1RE1LD_0RF0RE_0LA0RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_226_07 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RC_0LE0LD_1RF0RC_1RA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD1LC_0RE0RD_1LF0LC_1LA---_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_226_08 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0LA_1LE1RC_0LF0LE_1RA0RD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0RA_1RE1LC_0RF0RE_1LA0LD_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_226_09 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RC_0LD0LE_1LF1LA_1RB---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD0LC_0RD0RE_1RF1RA_1LB---_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_226_10 : ~halts (TM_from_str "1RB0RG_1LC0LF_0RD0LC_1LB1RE_0RA1RE_1RA1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0LD0RC_1RB1LE_0LA1LE_1LA1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_226_11 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LE1RD_1LC1RF_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RE1LD_1RC1LF_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_226_12 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RD1RE_0LF1LC_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LD1LE_0RF1RC_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_226_13 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LC_0RF1RE_1RB0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RC_0LF1LE_1LB0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_226_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RA1RD_1LE1RD_0RF0LE_0LD1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0LA1LD_1RE1LD_0LF0RE_0RD1LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_226_15 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LE1RD_1LE1RD_0RB0LE_0LD0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RE1LD_1RE1LD_0LB0RE_0RD0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_226_16 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RF_0LE1RA_1RF1LE_1RC0LA_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LF_0RE1LA_1LF1RE_1LC0RA_0RD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_226_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE1LF_1LF1LG_1LA0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_226_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0RE_1LA0LF_1LE1LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_226_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF0LG_1RA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_226_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LB_1RF0RG_1RD1RG_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_226_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RF---_1RA0LG_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_226_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0RF_1LC0LG_0LC1RF_---1LC") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_226_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1LB0LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_226_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1RC1LF_0LG0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
