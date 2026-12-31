(* BEC7_2546.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2546) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2546_00 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RF_---0LF_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LF_---0RF_1LB0RF_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2546_01 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RF_---0LF_1RB0LF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LF_---0RF_1LB0RF_1LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2546_02 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RG_---0LF_1RB0LF_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LG_---0RF_1LB0RF_1LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2546_03 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE1RF_0RB1LD_1RA0LE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE1LF_0LB1RD_1LA0RE_---1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=0 d1=0110 *)
Lemma bec7_2546_05 : ~halts (TM_from_str "1RB0RD_0RC1RC_1LA0RG_1LE0LD_0LF1LD_1LC---_0RC0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F C [0] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;0;1;0] [0;1;1] [0] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2546_07 : ~halts (TM_from_str "1RB0RD_0RC1RE_1LD1RF_1LB---_1LF0LE_1RA0RG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LE_1RD1LF_1RB---_1RF0RE_1LA0LG_0LD0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;0;1;0] [0;0;0;1] [0;0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] [0;0;0;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2546_10 : ~halts (TM_from_str "1RB0RD_0RC1RE_1LD1RG_0LB0RF_1LF0LG_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LE_1RD1LG_0RB0LF_1RF0RG_1LB0RF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2546_11 : ~halts (TM_from_str "1RB0RD_0RC1RE_1LD1RG_0LB0RF_1LF1RB_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LE_1RD1LG_0RB0LF_1RF1LB_1LB0RF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=1110 *)
Lemma bec7_2546_12 : ~halts (TM_from_str "1RB0RD_0RC1RF_0RD0LC_1LE0RG_1LF1RA_1LC1RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_0LD0RC_1RE0LG_1RF1LA_1RC1LE_---1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B C [1] [0] [0;0;0;0] [1;1;1;0] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;1;0] [1;1;1;1] [1;1;1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2546_13 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LC1RD_0LF1LE_0LD1LE_0RG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RC1LD_0RF1RE_0RD1RE_0LG1LA_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2546_14 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD0RD_1LE1RG_0RB0LB_0LE1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD0LD_1RE1LG_0LB0RB_0RE1LB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2546_15 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD0RD_1LE1RG_0RB1LD_---1RB_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD0LD_1RE1LG_0LB1RD_---1LB_1LA0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=1100 *)
Lemma bec7_2546_21 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1RE_0LE0LD_0RA0LC_1RG0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD1LE_0RE0RD_0LA0RC_1LG0LD_1RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [0] [0] [0;1;0;0] [1;1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1110 *)
Lemma bec7_2546_24 : ~halts (TM_from_str "1RB0RD_0RC1RG_0RD0LC_1LE0RG_1LF1RA_1LC1RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LG_0LD0RC_1RE0LG_1RF1LA_1RC1LE_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B C [1] [0] [0;0;0;0] [1;1;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.
