(* BEC7_2366.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2366) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2366_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_---0LD_1LE0RD_0LF1LE_1RG1LG_1RD1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2366_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_---1LD_1LA1RA_0LD0RF_1RG1RG_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_---1RD_1RA1LA_0RD0LF_1LG1LG_0LD0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=101 *)
Lemma bec7_2366_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA1LD_0LE0LA_0RA1RF_1RC1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA1RD_0RE0RA_0LA1LF_1LC1LG_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B D [1] [1] [0;0;1] [1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1] [1;0;1] [0;1;1] [1] [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=101 *)
Lemma bec7_2366_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA1LD_0LE0LA_0RA1RF_1RC1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA1RD_0RE0RA_0LA1LF_1LC1LG_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B D [1] [1] [0;0;1] [1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1] [1;0;1] [0;1;1] [1] [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2366_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LB0LD_1RE1RB_1LF0RG_---1LA_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RB0RD_1LE1LB_1RF0LG_---1RA_0LE1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;1;1;1] [1;1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [1;1;1;1] [1;0;1;1] [1;1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=01 *)
Lemma bec7_2366_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LF0LD_1RE0LG_1LA0RE_1LD---_0RC1LD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2366_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD0LD_1LE0RD_0LF1LE_1RC1LG_---1LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2366_07 : ~halts (TM_from_str "1RB0LC_1LC1RF_---0LD_0LE0RD_1LA1RG_1RD1LG_1LF0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1110 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0011 *)
Lemma bec7_2366_12 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD0RC_1LE0RA_1LF1LA_0RE1LF_---1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C C [0] [0] [0;1;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [0;0;1;1] [1;1;0;0] (@nil Sym) [0] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0011 *)
Lemma bec7_2366_13 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD0RC_1LE0RA_1LF1LA_1RB1LF_---1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C C [0] [0] [0;1;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [0;0;1;1] [1;1;0;0] (@nil Sym) [0] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2366_18 : ~halts (TM_from_str "1RB0LC_1RC---_0LD0RF_0RA1LE_---1LF_1RG0RF_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2366_19 : ~halts (TM_from_str "1RB0LC_1RC---_0LD0RF_0RE1LE_1RB1LF_1RG0RF_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=11011 *)
Lemma bec7_2366_20 : ~halts (TM_from_str "1RB0LC_1RC---_0LD0RG_0RA1LE_1LD0RF_1RD1RE_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0RD0LG_0LA1RE_1RD0LF_1LD1LE_1LD1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F D [0] [1] [1;0;0;1;1] [1;1;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1;1] [1;1;0;1;1] [1;0;0;1;0] (@nil Sym) [0] [1] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=11011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=11011 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2366_23 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_0LA1LE_0LG1LC_0RE0RF_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2366_24 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0RC_0LE1RE_1RB1LF_1LG1LD_0LF0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
