(* BEC7_2409.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2409) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2409_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_---1LA_1RA0RD_1LA0LF_1LG1RC_0RC1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2409_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_---1LA_1RA0RD_1LA0LF_1LG1RC_1RB1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2409_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_---1LA_1RA0RD_1LA0LF_1LG1RC_1RD1LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=001 *)
Lemma bec7_2409_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LD0LC_1RE0LB_0RF---_1RG1RD_0RA0RF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B E [0] [1] [1;0;1] [0;0;1] [0;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2409_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RB1LC_0RB1RA_1LA1LF_1LA1LG_0RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2409_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RD0LC_1LE1RG_---1LF_1LA1LB_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LD0RC_1RE1LG_---1RF_1RA1RB_1RC0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=011 *)
Lemma bec7_2409_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LA_---0LE_1LB1LC_1RG1RF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LF1RA_---0RE_1RB1RC_1LG1LF_1LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G B [0] [1] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [0] [1] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0LG_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0RG_0LC1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0RC_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0LC_0LC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0RC_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0LC_1LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0RC_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0LC_1LF0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0RC_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0LC_1LF0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0RC_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0LC_1LF0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA1RB_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA1LB_0LC1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_15 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_1RG1RF_1RA0RC_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_1LG1LF_1LA0LC_1RB1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_16 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_1RG1RF_1RA0RC_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_1LG1LF_1LA0LC_1RB1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_17 : ~halts (TM_from_str "1RB0LE_1LC0RE_---1LD_1RB0LD_1RG1RF_1RA0RC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---1RD_1LB0RD_1LG1LF_1LA0LC_1RB1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2409_18 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LA1LD_1LA0RF_0LA0RC_1RD1RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RA1RD_1RA0LF_0RA0LC_1LD1LG_---1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2409_19 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LA1LD_1RB1RA_0LF0RB_1LG---_1RD1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_20 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RE1LD_1RB0LD_0RB1RF_1RA0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LE1RD_1LB0RD_0LB1LF_1LA0LG_---1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_21 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RE1LD_1RB0LD_0RB1RF_1RA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LE1RD_1LB0RD_0LB1LF_1LA1LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2409_22 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RG1LD_1RB0LD_0RB1RF_1RA0RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LG1RD_1LB0RD_0LB1LF_1LA0LC_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2409_23 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD1LD_1LA0LF_0RC0RF_0LG0RE_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2409_24 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LE1LD_1LA0LF_0RC0RF_0LG0RE_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
