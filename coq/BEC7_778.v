(* BEC7_778.v — 16 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 778) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_778_00 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LE0LD_0RB0LC_0RB0RG_0RB0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RE0RD_0LB0RC_0LB0LG_0LB0LE_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_778_01 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1LE0RC_0RA0RC_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1RE0LC_0LA0LC_1LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_778_02 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RB0LD_0RE0LC_1RA0RC_0RE---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1LB0RD_0LE0RC_1LA0LC_0LE---_1LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_778_03 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RC_0LE0RE_---1LA_0LG1LG_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_778_04 : ~halts (TM_from_str "1RB1RG_0RC0RG_0LD---_0LD0LE_1RA1RF_1LD0RF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_0RD---_0RD0RE_1LA1LF_1RD0LF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_778_05 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1RC_0LE0LD_1RA0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1LC_0RE0RD_1LA0RF_1RE1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_778_06 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1LB_0LD1LA_0RF1RC_---1RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1RB_0RD1RA_0LF1LC_---1LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_778_07 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LB_0RE0RF_0RA1RF_1RA1RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RB_0LE0LF_0LA1LF_1LA1LD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_778_08 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD0LC_1RE0RF_1RA1RF_0RD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD0RC_1LE0LF_1LA1LF_0LD0RG_1RC---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_778_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1RG_1LB1RF_1RC1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1LG_1RB1LF_1LC1LC_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_778_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_0LF---_1RA---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_0RF---_1LA---_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_778_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_0LF0RE_1RA---_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_0RF0LE_1LA---_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=2 qL=- d1=10 *)
Lemma bec7_778_12 : ~halts (TM_from_str "1RB1RG_1LC1LG_0LD1LC_0RE1RA_1RF1RD_---0RD_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RG_0RD1RC_0LE1LA_1LF1LD_---0LD_1RE0RC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 2%nat A C (@nil Sym) (@nil Sym) [1;1] [1;0] [1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_778_13 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE0LF_1RF1RA_0RA0RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE0RF_1LF1LA_0LA0LE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_778_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0LF_0RE0LD_1LF1RA_1LD1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0RF_0LE0RD_1RF1LA_1RD1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_778_15 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RC_0LD0LE_1RF1LE_1RA0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LA0LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
