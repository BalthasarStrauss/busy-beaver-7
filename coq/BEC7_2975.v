(* BEC7_2975.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2975) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2975_00 : ~halts (TM_from_str "1RB1RE_0LB0LC_1LD0LF_0RA1LB_1RC0RG_---1LA_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0RC_1RD0RF_0LA1RB_1LC0LG_---1RA_1LE0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E B [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=111 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2975_04 : ~halts (TM_from_str "1RB1RE_0LB0RC_0RD1LF_1LE1RD_0LF1RC_1RG0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0LC_0LD1RF_1RE1LD_0RF1LC_1LG0RE_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2975_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RC_0RA0LD_1RG1RF_0RG---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB1RC_1RD0LC_0LA0RD_1LG1LF_0LG---_1LD0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G D [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=010 *)
Lemma bec7_2975_06 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD0LE_1LB0RF_1LC0LA_0RG---_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB1LC_1LD0RE_1RB0LF_1RC0RA_0LG---_0LD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat G B [0] [0] [0;0;0] [0;1;0] [0;0;0] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2975_07 : ~halts (TM_from_str "1RB1RE_0LC---_0RD0LB_1LE0RA_1LF1RE_1LC0RG_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0LD0RB_1RE0LA_1RF1LE_1RC0LG_1LF0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2975_10 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_1RA0LF_1LG1RD_0RF0LG_0LC0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D E [1] [1] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2975_11 : ~halts (TM_from_str "1RB1RE_0LC---_1LF1RD_1LE0LG_0RC0RA_1LD0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1RF1LD_1RE0RG_0LC0LA_1RD0RG_0RF0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=01 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2975_13 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_1LC0LG_1RG0RF_1RA0RE_1LC0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2975_14 : ~halts (TM_from_str "1RB1RE_0LC0LE_1LD1LC_0RA1RG_1LG1RF_0RA0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RE_1RD1RC_0LA1LG_1RG1LF_0LA0LD_---0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A D [0] [1] [1;0] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0] [0;1] [1;0] (@nil Sym) [0] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2975_16 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LD1LC_0RA1RG_1LG1RF_0RA0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LA_1RD1RC_0LA1LG_1RG1LF_0LA0LD_---0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A D [0] [1] [1;0] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0] [0;1] [1;0] (@nil Sym) [0] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2975_17 : ~halts (TM_from_str "1RB1RE_0LC0RA_1RB1LD_1LC0LF_1RA1LB_---0LG_1LE0LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D E [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2975_18 : ~halts (TM_from_str "1RB1RE_0LC0RB_0RA1LD_1LE1RE_1RF0LC_1RC0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LB_0LA1RD_1RE1LE_1LF0RC_1LC0LG_---1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=10000 *)
Lemma bec7_2975_22 : ~halts (TM_from_str "1RB1RE_0LC0RB_1RG1LD_1LE---_0LF0LB_1RD0RC_0RA0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C A [0] [0] [1;0;0;1;0] [1;0;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1;0] [1;0;0;0;0] [0;1;1;1;0] [1] [0] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=10000 *)
Lemma bec7_2975_23 : ~halts (TM_from_str "1RB1RE_0LC0RB_1RG1LD_1LE---_0LF0LB_1RD0RC_0RA0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C A [0] [0] [1;0;0;1;0] [1;0;0;0;0] [0;1;1;1;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=00001 *)
