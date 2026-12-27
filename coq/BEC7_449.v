(* BEC7_449.v — 16 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 449) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_449_00 : ~halts (TM_from_str "1RB1RG_0LC0RB_1LE1LD_0LC---_0LF1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_449_01 : ~halts (TM_from_str "1RB1RG_0RC---_0RD1RC_1LE1RA_1LF0RF_1RC0LF_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0LD1LC_1RE1LA_1RF0LF_1LC0RF_0RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_449_02 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RA_1LE0RG_0RC0LF_0LE1RE_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LA_1RE0LG_0LC0RF_0RE1LE_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_449_03 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_1LB0RA_0RF1RE_1LD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LE_1RB0LA_0LF1LE_1RD0LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_449_04 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD0RC_0LD0LE_1RF1LD_1RF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD0LC_0RD0RE_1LF1RD_1LF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_449_05 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RC_0RE0LF_1LF---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1LC_0LE0RF_1RF---_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_449_06 : ~halts (TM_from_str "1RB1RG_1LB1LC_1LD1RF_1LE1RD_0RC0LE_---0RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_1RD1LF_1RE1LD_0LC0RE_---0LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_449_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_0RF---_1LF1RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_0LF---_1RF1LG_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_449_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RG1LD_1LE0LD_0RF1RC_0RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LG1RD_1RE0RD_0LF1LC_0LB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_449_09 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LC_0LE0RF_0RC1LD_0RA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LD0RC_0RE0LF_0LC1RD_0LA0RD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_449_10 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1RC_0RB0LD_0LF0RA_1RA0RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1LC_0LB0RD_0RF0LA_1LA0LF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_449_11 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD---_1RA1LE_1RA0RF_1LB1RF_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD---_1LA1RE_1LA0LF_1RB1LF_0RD0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_449_12 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LC1LD_0LE1RB_1LA0LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_449_13 : ~halts (TM_from_str "1RB1RG_1RC0RG_0RD0LC_1LE0RF_1LC1RE_---1LA_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_0LD0RC_1RE0LF_1RC1LE_---1RA_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_449_14 : ~halts (TM_from_str "1RB1RG_1RC1LB_0RD0RC_1LE1RD_1LF0LG_---1RA_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_449_15 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1RC_1LE0LD_0RB0RF_0RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1LC_1RE0RD_0LB0LF_0LA0RC_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
