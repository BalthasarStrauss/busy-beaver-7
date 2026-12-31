(* BEC7_2915.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2915) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2915_00 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RF1RD_---0RE_0RB0RE_1LB1RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LF1LD_---0LE_0LB0LE_1RB1LC_1RA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2915_01 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RF1RD_0RE0RD_1LC---_1LB1RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LF1LD_0LE0LD_1RC---_1RB1LC_1RA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2915_02 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RF1RD_1RC0LE_1LF0LD_1LA0RF_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F F [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2915_03 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RF1RD_1RE0RD_1RC---_1LB1RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LF1LD_1LE0LD_1LC---_1RB1LC_1RA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2915_04 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RF1RD_1RE0RD_1RC---_1LG1RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LF1LD_1LE0LD_1LC---_1RG1LC_1RA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2915_05 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RF1RD_1RE0RD_1RC---_1RG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LF1LD_1LE0LD_1LC---_1LG1LF_1RA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=010 *)
Lemma bec7_2915_06 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE1LD_0LB0RF_1RF---_1RG1RD_0LA1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B G [0] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;1;0] (@nil Sym) [0] [1] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2915_07 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RF0RD_---0LE_1RC0LA_1LA0RC_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_1LF0LD_---0RE_1LC0RA_1RA0LC_1LD1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2915_08 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RF1RD_---0LE_0LA1RC_1LA0RC_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_1LF1LD_---0RE_0RA1LC_1RA0LC_0LD1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=01 *)
Lemma bec7_2915_09 : ~halts (TM_from_str "1RB1LG_1LC1RC_1LF1LD_1RE0RD_---0RC_1LA0LB_1LA0LF") c0.
Proof. solve_becpos7_vm 5000%N 1%nat G D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2915_10 : ~halts (TM_from_str "1RB1LG_1LC1RC_1RE1LD_0LB0RD_---0RF_1RB0LG_1LA0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2915_13 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LE0RD_---1RE_0RB1RF_1LG0RE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_0RE0LD_---1LE_0LB1LF_1RG0LE_0RA1RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [1] [0;1] [1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [0;1] [1;1;1] [1] [1] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=1000 *)
Lemma bec7_2915_16 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LA0LD_0RE0LC_1RF---_1RA0RF_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RA0RD_0LE0RC_1LF---_1LA0LF_0RA0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B D [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2915_18 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_0LE0LA_1RE0RF_1RG---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_0RE0RA_1LE0LF_1LG---_1LB0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat G C [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=001 *)
Lemma bec7_2915_19 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_1LE1RE_1RF0LF_1RA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_1RE1LE_1LF0RF_1LA0LF_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat F C [1] [0] [0;0;0] [0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2915_20 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LE0LD_1LE0LA_1RF0RA_1RB0RF_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2915_21 : ~halts (TM_from_str "1RB1LG_1LC1RG_0LA0LD_1RE---_0LF1LC_0RB1RF_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LG_0RA0RD_1LE---_0RF1RC_0LB1LF_1LF0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F G [1] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;0;1] [0;1] [1] [1] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2915_22 : ~halts (TM_from_str "1RB1LG_1RC---_0LD0RE_0LA1LD_1RF0RE_0RB0LC_0RF0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2915_23 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RF_1LF0LE_---1RF_0LA0RF_1LD0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G F [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2915_24 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1LE_1LF0LE_---1RF_0LA0RF_1LD0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G F [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
