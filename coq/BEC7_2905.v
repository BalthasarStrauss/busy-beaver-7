(* BEC7_2905.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2905) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2905_00 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RD1LB_1RE---_0LF0RE_0RG0LC_1LB0LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G E [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2905_01 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RD1LB_1RE---_0LF0RE_0RG0LG_1LB0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2905_02 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RF0RD_0LE---_1LB0RE_1RE---_1LB0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2905_03 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RF0RD_0LE---_1LB0RE_1RE1LE_0RF0LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2905_04 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RF0RD_0LE---_1LB0RE_1RF0RE_1LB0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2905_05 : ~halts (TM_from_str "1RB1LG_0LC1LB_---1LD_1RE0LA_1LA0RF_0RE1RD_1LD1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2905_06 : ~halts (TM_from_str "1RB1LG_0LC1LB_1LE0RD_1LA---_1RF1LD_1RG0RF_0LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 7%nat B G [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2905_07 : ~halts (TM_from_str "1RB1LG_0LC1LB_1LE0RD_1LA0RF_1RD1LD_1RG---_0LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 7%nat B G [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2905_08 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD0LB_0RE0RD_0LF1LC_1LA---_0LC0LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2905_09 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD0LD_1RE1LF_0LB1RD_1LA0RE_---1RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2905_10 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_1RE---_0RC0RF_1RB0RF_0LB0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2905_11 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RF0LD_0LE0RA_0RC1LF_1RD1LA_0RD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2905_12 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RF1LD_1LE1LB_0LB1LA_1RF0RA_0RF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2905_13 : ~halts (TM_from_str "1RB1LG_0LC1LE_1RE1RD_0LB0RA_1LF1LB_0LG1RC_0RD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2905_14 : ~halts (TM_from_str "1RB1LG_0LC1LE_1RF1RD_0LB1LA_1LD1LB_1RF0RA_0RF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2905_15 : ~halts (TM_from_str "1RB1LG_0LC1RA_0RE0LD_1RE0LC_1RF1LF_1LA0RF_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2905_16 : ~halts (TM_from_str "1RB1LG_0LC1RA_1LA0LD_1RE0LE_1RF0LD_1LA0RF_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2905_17 : ~halts (TM_from_str "1RB1LG_0LC1RA_1LA0LD_1RE0LE_1RF1RB_1LA0RF_---1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C F [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2905_18 : ~halts (TM_from_str "1RB1LG_0LC1RA_1LD1RD_1LE1RF_0RC0LE_0RG0RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LA_1RD1LD_1RE1LF_0LC0RE_0LG0LD_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2905_19 : ~halts (TM_from_str "1RB1LG_0LC1RA_1LF0LD_1RE0LD_1RF---_1LA0RF_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F F [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2905_20 : ~halts (TM_from_str "1RB1LG_0LC1RA_1LF0LD_1RE1RB_1RF---_1LA0RF_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F F [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2905_21 : ~halts (TM_from_str "1RB1LG_0LC1RA_1RD0LC_1RE---_1LF0RE_1RB1LA_1LE1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E E [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2905_22 : ~halts (TM_from_str "1RB1LG_0LC1RD_---0LD_1RE1LE_0LF0RB_1RA1LF_0RE0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2905_23 : ~halts (TM_from_str "1RB1LG_0LC1RD_---0LD_1RE1LE_0LF0RB_1RA1LF_1RA0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2905_24 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LA1LD_0RE---_1RF1LF_1LG0RB_1LA0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
