(* BEC7_1760.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1760) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_1760_00 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD1RA_1LB0LB_1LD1RG_1RE0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD1LA_1RB0RB_1RD1LG_1LE0LC_---0RB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C E (@nil Sym) (@nil Sym) [1;0;1] [1;0;0] [0;1;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1760_01 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LB1LD_1LE1LB_1RA0LD_0RA1RE_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1760_02 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE---_1RB0LE_1RG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE---_1LB0RE_1LG1LB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=011 *)
Lemma bec7_1760_03 : ~halts (TM_from_str "1RB0RF_0RC1RF_1RD0LD_1LE0LC_1LA1LC_0LF0RG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1760_04 : ~halts (TM_from_str "1RB0RF_1LC0LB_---0LD_1RE0RG_1RA1RF_1LD1RE_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_---0RD_1LE0LG_1LA1LF_1RD1LE_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1760_05 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RE1LD_0LB---_1RF1LB_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_1760_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LF0LD_0RE1LB_0LB---_1RA1RG_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RF0RD_0LE1RB_0RB---_1LA1LG_1RD1LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat F B (@nil Sym) (@nil Sym) [1;0;1] [1;1;1] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1760_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE0LD_1LB1LG_1RA0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_1RE0RD_1RB1RG_1LA0LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1760_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB0LC_1RB0RE_0LG0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB0RC_1LB0LE_0RG0LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1760_09 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1LE_0RF---_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1RE_0LF---_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1760_10 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0RG0RA_1RD0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_1LD0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1760_11 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1RG_1RA1RF_0LD---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1LG_1LA1LF_0RD---_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1760_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE0LC_---1LA_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE0RC_---1RA_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1760_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LD0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RD0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1760_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_1RF0RA_0LG1RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_1LF0LA_0RG1LA_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1760_15 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LC_0LE---_1LF0LF_1LA0LE_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G A [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1760_16 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD1RC_1LA0LD_1RA1RG_0RA0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD1LC_1RA0RD_1LA1LG_0LA0RB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1760_17 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LB0RD_---0RE_1RF0LB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LD_1RB0LD_---0LE_1LF0RB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1760_18 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1RF_1LE0LG_1RB0LE_---1RA_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD1LF_1RE0RG_1LB0RE_---1LA_1LE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1760_19 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RA_1RF0LE_0LF1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LA_1LF0RE_0RF1LB_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1760_20 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_1LE0LC_1RB0LE_1RB1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LF_1RE0RC_1LB0RE_1LB1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1760_21 : ~halts (TM_from_str "1RB0RG_1LC---_1LE1LD_1LE1LB_1RF0LC_0RG0RG_0RA1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1760_22 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RE0RD_1LB1RD_---1RF_1LA1RC_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_1LE0LD_1RB1LD_---1LF_1RA1LC_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_1760_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0LD_1LE0LD_0RE1LF_1LB---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0RD_1RE0RD_0LE1RF_1RB---_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D E [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1760_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RG1RD_1RC1LE_---0LF_1LD0LF_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LG1LD_1LC1RE_---0RF_1RD0RF_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.
