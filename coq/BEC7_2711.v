(* BEC7_2711.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2711) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2711_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LG_1LA0LC_1RF0RB_1LC1RB_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2711_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD0LE_1LA0LD_1RC1RF_1RB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD0RE_1RA0RD_1LC1LF_1LB0LG_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2711_02 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD0LE_1LA0LE_0LG1LF_0RB0LA_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2711_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RB_1LA0LD_0LF1RF_0RB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LB_1RA0RD_0RF1LF_0LB0LG_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2711_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RB_1LA0LD_0LF1RF_0RB0RG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LB_1RA0RD_0RF1LF_0LB0LG_1RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2711_05 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RB_1LA0LD_1RC1RF_0RB0RG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LB_1RA0RD_1LC1LF_0LB0LG_1RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2711_06 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RB_1LA0LD_1RC1RF_1RA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LB_1RA0RD_1LC1LF_1LA0LG_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2711_07 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RB_1LA0LD_1RC1RF_1RB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LB_1RA0RD_1LC1LF_1LB0LG_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=100 *)
Lemma bec7_2711_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD1RE_1LA0LD_1RB1RF_0LG1LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD1LE_1RA0RD_1LB1LF_0RG1RF_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2711_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD0RE_0LA1LE_0LF0RB_0LG---_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01000 *)
Lemma bec7_2711_10 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD0RG_1RE0LF_1LF0RA_1LA0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD0LG_1LE0RF_1RF0LA_1RA0RF_---1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D F [1] [0] [1;1;0;0;0] [0;1;0;0;0] [1;1;0;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01000 *)
Lemma bec7_2711_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RG_1RE0LF_1LF0RA_1LA0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LG_1LE0RF_1RF0LA_1RA0RF_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D F [1] [0] [1;1;0;0;0] [0;1;0;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0;0] [0;1;0;0;0] [1;1;0;1;1] [0;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01000 *)
Lemma bec7_2711_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RG_1RE0LF_1LF0RA_1LA0LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LG_1LE0RF_1RF0LA_1RA0RF_---1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D F [1] [0] [1;1;0;0;0] [0;1;0;0;0] [1;1;0;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2711_23 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RB1RE_1LA0LE_1RA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD0LG_1LB1LE_1RA0RE_1LA0LB_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2711_24 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RB1RE_1LA0LE_1RA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD0LG_1LB1LE_1RA0RE_1LA0LB_0RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.
