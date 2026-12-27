(* BEC7_175.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 175) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_175_00 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1RE_0LF0RA_1LB0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1LE_0RF0LA_1RB0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_175_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1RE_0RF1RB_1RE0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LB_1LE0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_175_02 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LB1RE_---0RF_1RD0RG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RB1LE_---0LF_1LD0LG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_175_03 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LD_0LC1RF_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RD_0RC1LF_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_175_04 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0RF_1RB1RD_0RA0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0LF_1LB1LD_0LA0RB_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_175_05 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LC_1LE0RE_1RF1LC_1RA1LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LD0RC_1RE0LE_1LF1RC_1LA1RA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_175_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_---0RF_0LD0RG_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_---0LF_0RD0LG_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_175_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1LF0RA_0RG1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1RF0LA_0LG1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_175_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RC_0LE0LD_1RF1LC_1LA1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LC_0RE0RD_1LF1RC_1RA1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_175_09 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_175_10 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RF_0RA1LE_0LD0LE_0RA0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LF_0LA1RE_0RD0RE_0LA0RC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_175_11 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RF_0RB1LE_0RF0LE_0LC0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LF_0LB1RE_0LF0RE_0RC0LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_175_12 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RB_1RB0LE_0LD1LC_1LA1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LB_1LB0RE_0RD1RC_1RA1LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_175_13 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD0RB_0LF0LE_0LD1LC_0RA---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD0LB_0RF0RE_0RD1RC_0LA---_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_175_14 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0RD_1RE1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0LD_1LE1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_175_15 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RE_0LE---_0RF1RE_1LG0RF_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LE_0RE---_0LF1LE_1RG0LF_0RG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_175_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RA1RE_1LF0LG_1RA0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_175_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LE_1LF1LG_1RA1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_175_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LA_1LF0LE_1LG0RC_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_175_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE0LF_1LC0RF_0LD1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_175_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_0LC0LG_0LF1LG_1RA---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_175_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RA---_1LC0LG_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_175_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RE1LB_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_175_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_0LF0RE_1LG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_175_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LC0LF_1LG1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.
