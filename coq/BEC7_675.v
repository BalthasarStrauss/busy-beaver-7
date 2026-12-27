(* BEC7_675.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 675) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_675_00 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RD0LC_1LE1RB_1LC1RE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_0LD0RC_1RE1LB_1RC1LE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_675_01 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RD1RC_1LE0RC_1RB0LF_0LE1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_1LD1LC_1RE0LC_1LB0RF_0RE1RD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_675_02 : ~halts (TM_from_str "1RB1RC_1RC0LC_1LD0RB_1RE1LC_0LA1RF_0RG0RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RC_1RD0LB_1LE1RC_0RA1LF_0LG0LE_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 2%nat B C (@nil Sym) (@nil Sym) [1;1] [0;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_675_03 : ~halts (TM_from_str "1RB1RC_1RC1RD_1LB0RG_1RG1LE_---0LF_1LD0LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LD_1RB0LG_1LG1RE_---0RF_1RD0RF_1LA0LC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A F (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_675_04 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_675_05 : ~halts (TM_from_str "1RB1RD_0LC0RB_1RF1LD_0LE1LD_1RA0LF_1RB1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_675_06 : ~halts (TM_from_str "1RB1RD_0LC1RG_0RD1LD_1LE0RA_1LF1RE_0RB0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1LG_0LD1RD_1RE0LA_1RF1LE_0LB0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_675_07 : ~halts (TM_from_str "1RB1RD_1LB0LC_1RD1LC_1RE0RD_1LF0RE_0LB1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=10 d1=1 *)
Lemma bec7_675_08 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA0RE_0RF0LE_0LB1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA0LE_0LF0RE_0RB1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B C D [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_675_09 : ~halts (TM_from_str "1RB1RD_1RC0RF_0RD---_1LE0RD_0LE1LA_1RG0LA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0LD---_1RE0LD_0RE1RA_1LG0RA_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_675_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RF_1LE0RD_0LE0LA_1LA1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA0LF_1RE0LD_0RE0RA_1RA1LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_675_11 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LF0LF_1RB1LD_---0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_675_12 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RB1LE_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_675_13 : ~halts (TM_from_str "1RB1RD_1RC1LC_1RD0LF_1LE0RG_---0LA_1LC1LB_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_675_14 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RF_0RG1LE_1RC0LE_1RA---_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0LF_0LG1RE_1LC0RE_1LA---_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_675_15 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD0RG_0RC0RE_1LF0LE_1RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_1RD0LG_0LC0LE_1RF0RE_1LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_675_16 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LA1RD_1RC---_1LB1LF_1LG0LF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LA_1RA1LD_1LC---_1RB1RF_1RG0RF_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_675_17 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RE_1LB1RD_0RF0LA_1RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RB_1RD1LE_1RB1LD_0LF0RA_1LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_675_18 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0LF_0LE1LG_1RC1LE_1RB1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_675_19 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD1LE_0LE0LD_0RA0LC_0RG0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD1RE_0RE0RD_0LA0RC_0LG0RA_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_675_20 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LB_1RG0RF_0RC---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RB_1LG0LF_0LC---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_675_21 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0LE0LB_1RF0RG_0LE0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0RE0RB_1LF0LG_0RE0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_675_22 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RE0LC_0LF1RF_0RA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LE0RC_0RF1LF_0LA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_675_23 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD0RC_0LA1LF_1LA0LB_1LG1LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_675_24 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0LC_0RA1LC_1RF0RG_0RB0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD0RC_0LA1RC_1LF0LG_0LB0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
