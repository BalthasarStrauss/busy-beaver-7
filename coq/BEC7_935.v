(* BEC7_935.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 935) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_935_00 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA1RC_1RE0LA_1RF---_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RA1LC_1LE0RA_1LF---_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_935_01 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_1LE0LF_1RB0LE_---1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LF_1RE0RF_1LB0RE_---1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_935_02 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RD_1LE0LB_1RB0LE_1RA1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LD_1RE0RB_1LB0RE_1LA1LB_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_03 : ~halts (TM_from_str "1RB0RG_1LB1RC_0RA1LD_1LE1RD_0RF0LE_0LD1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1LC_0LA1RD_1RE1LD_0LF0RE_0RD1LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_935_04 : ~halts (TM_from_str "1RB0RG_1LC0LG_0RD0LC_1LB1RE_1RA1LF_0RA1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_0LD0RC_1RB1LE_1LA1RF_0LA1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_935_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_1LE0LD_1RB0LD_1RA1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_1RE0RD_1LB0RD_1LA1LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_935_06 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LC_0LE1RF_1LC1RE_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RC_0RE1LF_1RC1LE_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_07 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_1LC---_1LE0RA_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_1RC---_1RE0LA_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_08 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LD_1RF1RF_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RD_1LF1LF_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0RF0RA_1LF0LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0LF0LA_1RF0RB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_935_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RB1RD_1LE1RD_0LC0LE_0RA1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0LB1LD_1RE1LD_0RC0RE_0LA1LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_935_11 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LA_1LE1RD_0RF0LE_0LC1RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1RA_1RE1LD_0LF0RE_0RC1LA_0LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_12 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RB_0LD1LE_---1LF_1RF1RB_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LB_0RD1RE_---1RF_1LF1LB_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_935_13 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD---_1RE1RA_0LB1RG_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1LD---_1LE1LA_0RB1LG_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B F F (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LG_0LF0LE_1RA0RB_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_935_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0RE_1RF0LG_1LD1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RA_1LF0LG_1RC0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1RF0LG_0RA1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0RC_1LF0LG_1RA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LA0LF_0LG1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1LF0LG_1RA1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LC0LE_1LF0LG_1LA0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_935_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LC0LE_1LF0LG_1RA0LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_935_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE---_1LA0LF_1LD1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_935_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_0LG0LF_0RG1LD_1RC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
