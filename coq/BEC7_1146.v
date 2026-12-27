(* BEC7_1146.v — 10 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1146) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1146_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1LE1LC_1LF0RA_0RA---_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_1RE1RC_1RF0LA_0LA---_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1146_01 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_1RA0LC_0LF1RF_0LB0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_1LA0RC_0RF1LF_0RB0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1146_02 : ~halts (TM_from_str "1RB1RG_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_0LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1146_03 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LC_0LE0RC_0RF1LD_1RF0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LD0RC_0RE0LC_0LF1RD_1LF0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1146_04 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RC_0LD0LE_0RA0LF_1LE1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LC_0RD0RE_0LA0RF_1RE1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1146_05 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RB_1LF0LE_0RF0LD_1LE0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1LB_1RF0RE_0LF0RD_1RE0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1146_06 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD1RC_1LE1RA_1LF1RA_0RD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LE_0LD1LC_1RE1LA_1RF1LA_0LD0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1146_07 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RC_0RA0LE_1RF1LE_---1RG_1LG0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1146_08 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD0RD_1LF1LE_1RC0LE_0RB---_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD0LD_1RF1RE_1LC0RE_0LB---_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1146_09 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RB_1RF0LE_0LD1LC_1LC1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LB_1LF0RE_0RD1RC_1RC1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
