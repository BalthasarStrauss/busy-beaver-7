(* BEC7_2529.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2529) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2529_00 : ~halts (TM_from_str "1RB0RC_1LC---_0RA1RD_1LD1RE_1LF1RA_1RE1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LA1LD_1RD1LE_1RF1LA_1LE1RG_1RB0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D F [1] [0] [1;0;1;1] [1;1;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;1] [1;1;1;1] [0;1;1;1] (@nil Sym) [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=110 *)
Lemma bec7_2529_02 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1LC_1RF1RE_1RA0LF_1LE0LG_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1RC_1LF1LE_1LA0RF_1RE0RG_0RC0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A C [1] [1] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=110 *)
Lemma bec7_2529_03 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1LC_1RF1RE_1RA0LF_1LE0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1RC_1LF1LE_1LA0RF_1RE0RG_0RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A C [1] [1] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=110 *)
Lemma bec7_2529_04 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1LC_1RF1RE_1RA0LF_1LE0LG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LD1RC_1LF1LE_1LA0RF_1RE0RG_0RC1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A C [1] [1] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2529_12 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0LE0LF_1LB1RF_0RE1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0RE0RF_1RB1LF_0LE1LG_1LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2529_13 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0LE1RD_1LB1RF_0RE1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0RE1LD_1RB1LF_0LE1LG_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2529_14 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0LE1RD_1LB1RF_0RE1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0RE1LD_1RB1LF_0LE1LG_1LD0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2529_15 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE0LF_1LB1RF_0RB1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE0RF_1RB1LF_0LB1LG_1LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2529_16 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE0LF_1LB1RF_0RE1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE0RF_1RB1LF_0LE1LG_1LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2529_17 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE0LF_1LB1RF_1LA1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE0RF_1RB1LF_1RA1LG_1LD0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2529_18 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE0LF_1LB1RF_1LE1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE0RF_1RB1LF_1RE1LG_1LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2529_19 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE0LF_1LB1RF_1RA1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE0RF_1RB1LF_1LA1LG_1LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2529_20 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE0LF_1LB1RF_1RB1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE0RF_1RB1LF_1LB1LG_1LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2529_21 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE0LF_1LB1RF_1RC1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE0RF_1RB1LF_1LC1LG_1LD0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2529_22 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE0LF_1LB1RF_1RG1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE0RF_1RB1LF_1LG1LG_1LD0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2529_23 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_1RG0LE_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_1LG0RE_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2529_24 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_0RE0LD_1LB1RG_1RD0RE_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_0LE0RD_1RB1LG_1LD0LE_1LF0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G D [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
