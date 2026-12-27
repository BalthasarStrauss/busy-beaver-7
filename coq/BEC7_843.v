(* BEC7_843.v — 7 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 843) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_843_00 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_0LD1LA_0RF1LC_---1RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_0RD1RA_0LF1RC_---1LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_843_01 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RE0LD_1LC1RF_1LD0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0LE0RD_1RC1LF_1RD0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_843_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1RC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1LC0RE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_843_03 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LC_1LE1RF_1LC1RE_1LC0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0LD0RC_1RE1LF_1RC1LE_1RC0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_843_04 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0RA_1LB1LE_0RF0LB_0RC1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD0LA_1RB1RE_0LF0RB_0LC1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_843_05 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RC_0LD0LB_1LF1RF_0RA0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0LC_0RD0RB_1RF1LF_0LA0RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_843_06 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LC1RD_0RE1LD_1RA0LF_0LD---_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1RC1LD_0LE1RD_1LA0RF_0RD---_0LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1] [1] [1;1] [1;0] 5000%N. Qed.
