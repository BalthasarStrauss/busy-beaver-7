(* BEC7_2968.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2968) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2968_01 : ~halts (TM_from_str "1RB1RD_1LC1RD_1LF1LD_0LE0LG_0RC1LB_1RA---_0LA0RF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D D [1] [1] [1;1;0] [1;0;0] [1;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=010 *)
Lemma bec7_2968_02 : ~halts (TM_from_str "1RB1RD_1LC1RD_1LG1LD_0LE0LF_1RA1LB_0LA0RE_0RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A A [0] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=010 *)
Lemma bec7_2968_03 : ~halts (TM_from_str "1RB1RD_1LC1RD_1LG1LD_0LE0LF_1RA1LB_0LA0RE_0RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A A [0] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2968_04 : ~halts (TM_from_str "1RB1RD_1LC1RD_1LG1LD_0LE0LF_1RE1LB_0LA0RG_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D D [1] [1] [1;1;0] [1;0;0] [1;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2968_05 : ~halts (TM_from_str "1RB1RD_1LC1RE_0LE1RA_1RE0RD_0LF1LE_1RG1LB_0RF---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=100 *)
Lemma bec7_2968_06 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LD0LC_0RA1LB_1RA1RF_---0LG_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LE_1RD0RC_0LA1RB_1LA1LF_---0RG_0LD1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2968_07 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LD0LC_1RE1LG_0RF---_1RB0RA_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_0RD0RC_1LE1RG_0LF---_1LB0LA_0LA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2968_09 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RD0LC_1LE0LA_0LF0RE_1RG0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_0LD0RC_1RE0RA_0RF0LE_1LG0LB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2968_10 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RD0LC_1LE0LA_0LF0RE_1RG1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_0LD0RC_1RE0RA_0RF0LE_1LG1LB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2968_11 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RD0LC_1LE1LE_0LF0RE_1RG1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_0LD0RC_1RE1RE_0RF0LE_1LG1LB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2968_13 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0RD_1RE0LD_0RB0LA_---1RG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0LD_1LE0RD_0LB0RA_---1LG_0RA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2968_14 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0RD_1RE0LD_0RB0LA_---1RG_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0LD_1LE0RD_0LB0RA_---1LG_0RG0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2968_15 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0RD_1RE0LD_0RB0LA_---1RG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0LD_1LE0RD_0LB0RA_---1LG_1RE0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2968_16 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0RD_1RE0LD_0RB0LF_---1RG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0LD_1LE0RD_0LB0RF_---1LG_0RA0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=010 *)
Lemma bec7_2968_17 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RG1LD_0RE0LB_1RA1LE_0LC---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_1LG1RD_0LE0RB_1LA1RE_0RC---_1LB0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat E C [0] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;1;0] (@nil Sym) [0] [1] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2968_18 : ~halts (TM_from_str "1RB1RD_1LC1RG_---0LD_0RE0LF_1RA0RC_1RB0LD_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_---0RD_0LE0RF_1LA0LC_1LB0RD_1LB1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2968_20 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RF0LD_0LE0LC_1RA0RC_1RE---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_0LF0RD_0RE0RC_1LA0LC_1LE---_1LB1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2968_21 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RF0LD_0RE0LC_1RA0RC_0LA---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_0LF0RD_0LE0RC_1LA0LC_0RA---_1LB1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2968_22 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RF0LD_0RE0LC_1RA0RC_0LG---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_0LF0RD_0LE0RC_1LA0LC_0RG---_1LB1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
