(* BEC7_564.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 564) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_564_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0LC1LB_1RD1RF_1RB1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_0RC1RB_1LD1LF_1LB1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_564_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB1RE_1RA1RF_0RA0RD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB1LE_1LA1LF_0LA0LD_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_02 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LC_0RA1RF_0LF1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RC_0LA1LF_0RF1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_03 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LE_1LD1RF_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RE_1RD1LF_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_564_04 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0RF_1RA1RD_0RE0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0LF_1LA1LD_0LE0RB_---0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_05 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LC_0LE0RA_0RB0LF_0RE1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LD0RC_0RE0LA_0LB0RF_0LE1RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0RF0RA_0LD1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0LF0LA_0RD1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1RF0RA_1LF1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1LF0LA_1RF1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_08 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD1RC_1LE0LD_0RF0LD_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RA_1RD1LC_1RE0RD_0LF0RD_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_564_09 : ~halts (TM_from_str "1RB0RG_1RC0RB_0LD1RA_1LF1LE_0LF0LF_1LA0LD_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_564_10 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RG_0RB0LE_1LD0LD_1RA---_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LG_0LB0RE_1RD0RD_1LA---_1LC0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_564_11 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0LE_0LA0RG_1LC0LF_---1LC_0RD1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_564_12 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0RD_1RE0RG_1LF0RE_0LF0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1LD0LD_1LE0LG_1RF0LE_0RF0RA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F A [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE---_1LF0LE_1LG0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_564_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1LA0RG_0RD0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_564_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LE_1LF1LG_1LA0RC_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_564_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LG_1LF1LG_1RA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LF0RD_1RE1LG_1LA0RE_0RE0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RA1LF_1LG0LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RC1LF_1LG0LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0RF_1LC0LG_0LA0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_0LC1LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_1RE0RA_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_564_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RF1LD_0RD0LE_1LA0LG_1RB---_0RC1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_564_24 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LA0RD_0RC0LD_1RC0LF_1LE1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
