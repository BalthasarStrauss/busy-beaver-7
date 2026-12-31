(* BEC7_2950.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2950) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=101000 *)
Lemma bec7_2950_00 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LF1LD_0LB0LE_1LC---_0LB1LA_0RA0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A G [1] [0] [0;0;1;0;0;0] [1;0;1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0;0;0] [1;0;1;0;0;0] [1;1;0;1;0;1] [1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2950_01 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0RD_1LE1RD_0LE0RF_0LB0RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_1LA0LD_1RE1LD_0RE0LF_0RB0LD_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2950_02 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0RD_1LE1RD_0LF0RC_0LF1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_1LA0LD_1RE1LD_0RF0LC_0RF1RA_1RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2950_03 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RF0LD_0RA1LE_1LC1RC_1RD0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_1LF0RD_0LA1RE_1RC1LC_1LD0LA_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2950_04 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RF0LD_0RA1LE_1LC1RC_1RD0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_1LF0RD_0LA1RE_1RC1LC_1LD0LE_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2950_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LB0RD_1LE1RD_0LE0RC_1RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LF_0RB0LD_1RE1LD_0RE0LC_1LG---_1LB0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2950_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LB0RD_1LE1RD_0LE0RC_1RG---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LF_0RB0LD_1RE1LD_0RE0LC_1LG---_1LB1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2950_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LD0LC_0LE0RD_0RB---_0LG0RD_1LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2950_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LD0LC_0LE1LB_0RB---_0LG0RF_0RD1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2950_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LD0LC_1LE0RD_1RB---_0LG0RD_1LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2950_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LD0LC_1LE1LB_1RB---_0LG0RF_0RD1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2950_12 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LF0RD_1LE1RD_0LE0RC_1LA1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_0RF0LD_1RE1LD_0RE0LC_1RA1LA_1RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2950_13 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LF0RD_1LE1RD_0LE0RC_1LA1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_0RF0LD_1RE1LD_0RE0LC_1RA1LA_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2950_14 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LD0LC_0LE0RD_0RF---_1LA1LF_0LF0RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2950_15 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1RE0RG_0RF0LE_1LG---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1LE0LG_0LF0RE_1RG---_0RA0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat G E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2950_16 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0RD_1LE1RD_0LE0RF_0LB0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_1LA0LD_1RE1LD_0RE0LF_0RB0LD_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2950_17 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0RD_1LE1RD_0LF0RC_0LF1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_1LA0LD_1RE1LD_0RF0LC_0RF1RA_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2950_18 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RB0RD_1LE1RD_0LE0RF_0LB0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_1LB0LD_1RE1LD_0RE0LF_0RB0LD_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2950_19 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RB0RD_1LE1RD_0LF0RC_0LF1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_1LB0LD_1RE1LD_0RF0LC_0RF1RA_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D F [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2950_20 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RF0LD_0RA1LE_1LC1RC_1RD0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_1LF0RD_0LA1RE_1RC1LC_1LD0LA_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2950_23 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0RD_1RG1LE_1RA0LF_1LD0LE_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LF0LD_1LG1RE_1LA0RF_1RD0RE_1LE0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2950_24 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1RD_0RG1LE_1LF1RF_0RA0LD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LG1LD_0LG1RE_1RF1LF_0LA0RD_1LF0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G E [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
