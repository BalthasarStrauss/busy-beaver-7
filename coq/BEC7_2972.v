(* BEC7_2972.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2972) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2972_00 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RC_1LE0LD_1LA1LA_1RG0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LC_1RE0RD_1RA1RA_1LG0LB_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2972_01 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RC_1LE0LG_0LB0LF_0RC1LD_---0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=100 *)
Lemma bec7_2972_02 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RE_1LE1LC_1RB0LD_0RC1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LE_1RE1RC_1LB0RD_0LC1RG_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 7%nat C D [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2972_03 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RG_1LE0LD_0RE1LA_1RA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LG_1RE0RD_0LE1RA_1LA0LB_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G D [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2972_04 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RG_1LE0LD_1LA1LA_1RA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LG_1RE0RD_1RA1RA_1LA0LB_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G D [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2972_05 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RG_1LE0LD_1RB1LA_1RA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LG_1RE0RD_1LB1RA_1LA0LB_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G D [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2972_06 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RG_1LE0LD_1RB1LA_1RA0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LG_1RE0RD_1LB1RA_1LA0LB_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G D [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2972_07 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RG_1LE0LD_1RB1LA_1RE0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA0LG_1RE0RD_1LB1RA_1LE0LB_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G D [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2972_08 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RB_0RG0LE_0LD0RF_1RC---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD0LB_0LG0RE_0RD0LF_1LC---_1RC1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2972_09 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RC_1LE1RF_0RA1LD_0RF0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA0LC_1RE1LF_0LA1RD_0LF0RE_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2972_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA1RF_1RE0LF_1LD1RC_0RB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA1LF_1LE0RF_1RD1LC_0LB0RD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=1110 *)
Lemma bec7_2972_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_0RD0LE_1LE1RB_0LF0LC_1LC0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_0LD0RE_1RE1LB_0RF0RC_1RC0LG_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A F [0] [0] [1;0;1;0] [1;1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;0] [1;1;1;0] [0;1;1;0] [1;1] [0] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2972_14 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0LF_0RB1RE_1LF1RC_0RG1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA0RF_0LB1LE_1RF1LC_0LG1RE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E E [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=1101 *)
Lemma bec7_2972_19 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1LF_0RF1RE_0LC0LD_1LE0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD1RF_0LF1LE_0RC0RD_1RE0LA_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [0] [0] [1;1;0;0] [1;1;0;1] [1;1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [1;1;0;1] [0;1;0;0] [1;1;0;1] [0] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2972_21 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB0LE_1LF0LG_0LB0LF_0RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2972_22 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB0LE_1LF0RA_0LB0LG_---0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2972_23 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB0LE_1LF0RA_0LG0LF_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2972_24 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB0LE_1LF0RA_0LG0LF_1RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
