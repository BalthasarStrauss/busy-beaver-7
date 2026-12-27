(* BEC7_250.v — 14 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 250) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_250_00 : ~halts (TM_from_str "1RB1RG_0LB1LC_1LD0LF_0LE---_1LA1RE_1RF0RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_1RD0RF_0RE---_1RA1LE_1LF0LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_250_01 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RD1LC_1RA0RE_0RF1RE_1LB1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_1LD1RC_1LA0LE_0LF1LE_1RB1LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_250_02 : ~halts (TM_from_str "1RB1RG_0LC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=00 d1=10 *)
Lemma bec7_250_03 : ~halts (TM_from_str "1RB1RG_0LC1LF_0RE1LD_0LB0LD_0RA0RC_---1LE_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RF_0LE1RD_0RB0RD_0LA0LC_---1RE_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D C [0;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_250_04 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_250_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_0LC1LF_0RF1LB_1RA---_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE0RD_0RC1RF_0LF1RB_1LA---_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_250_06 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE---_1LG0LF_0RE1LC_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE---_1RG0RF_0LE1RC_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C F [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_250_07 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1LE0LD_0RE1RF_0RG0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1RE0RD_0LE1LF_0LG0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_250_08 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1LE0LD_0RF0RB_0RA1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1RE0RD_0LF0LB_0LA1LE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_250_09 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1RC_1LE0LD_0RB0RD_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1LC_1RE0RD_0LB0LD_0LG---_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_250_10 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RF_1LB0LE_0LF0LD_0RC0RA_0LD---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_250_11 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RA_1LF1RE_1RD1RD_0RC0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD1LA_1RF1LE_1LD1LD_0LC0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_250_12 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_250_13 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1RC_0LE0LD_1RF1LD_0RA0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1LC_0RE0RD_1LF1RD_0LA0RF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
