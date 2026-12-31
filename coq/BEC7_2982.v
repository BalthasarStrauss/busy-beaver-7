(* BEC7_2982.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2982) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2982_07 : ~halts (TM_from_str "1RB1RE_1LC---_0LG1LD_1RA0LF_1LD0RE_0LB0RF_1RB0RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2982_08 : ~halts (TM_from_str "1RB1RE_1LC---_0LG1LD_1RA0LF_1LD0RE_0LB1LC_1RB0RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2982_09 : ~halts (TM_from_str "1RB1RE_1LC---_0LG1RD_0RA0RE_0RF0LA_1LB1RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0RG1LD_0LA0LE_0LF0RA_1RB1LA_1RD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2982_10 : ~halts (TM_from_str "1RB1RE_1LC---_0RA1LD_1LC0LD_1LC1RF_1RG0RF_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0LA1RD_1RC0RD_1RC1LF_1LG0LF_1LA1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2982_11 : ~halts (TM_from_str "1RB1RE_1LC---_0RD0LC_1LB1RE_1RG1RF_0RG0LC_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0LD0RC_1RB1LE_1LG1LF_0LG0RC_1LC0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2982_12 : ~halts (TM_from_str "1RB1RE_1LC---_0RD0LC_1LB1RE_1RG1RF_0RG0RD_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0LD0RC_1RB1LE_1LG1LF_0LG0LD_1LC0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2982_13 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1LD_0RA0RF_1RG1LD_0RC0LB_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RE1RD_0LA0LF_1LG1RD_0LC0RB_1LC1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D D [1] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;0;1] (@nil Sym) [1] [1] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2982_15 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1LD_1RA0LF_1LD0RE_0LB1LC_1RF0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2982_16 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1LD_1RA0LF_1LD0RE_0LB1LC_1RF1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2982_19 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0LF0RA_1LF1LD_0LG1RF_1RB1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [1] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2982_22 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0LG_0RF1RG_1RA0RE_0LC0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2982_23 : ~halts (TM_from_str "1RB1RE_1LC---_1RG1LD_0RE0LD_0LB1RF_1RG0RB_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LG1RD_0LE0RD_0RB1LF_1LG0LB_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat G D [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2982_24 : ~halts (TM_from_str "1RB1RE_1LC---_1RG1LD_1RA0LF_1LD0RE_0LB0RF_1LD1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
