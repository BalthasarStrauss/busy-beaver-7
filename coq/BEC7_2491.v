(* BEC7_2491.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2491) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2491_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF1LG_1RA0RC_1RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B B [0] [1] [0;0;1;0] [0;0;0;1] [0;0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [1;1;1;0] [0;0;0;1] [0] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2491_02 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF1LG_1RB0LB_1RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B B [0] [1] [0;0;1;0] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [1;1;1;0] (@nil Sym) [0] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2491_04 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LA0LD_1LB1RE_0LC1RF_1RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1RA0RD_1RB1LE_0RC1LF_1LG---_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2491_06 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LF1LD_1LE---_0LB0RG_1LG0RC_1RA1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2491_07 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LG_0LD0RC_1LE0LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2491_08 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB0RD_1RA0LG_0LB0RC_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2491_09 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LE0LG_1RA0RG_---1RE_0LB1LB") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2491_10 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LE0LG_1RA0RG_---1RE_1RB1LB") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2491_11 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LE0LG_1RA1LC_---1RE_0LB1LB") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2491_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1RC---_1LG1LF_0LB0RG_1RA1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2491_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB1LC_1RA0LG_0LB0RE_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2491_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG1LD_0LE---_1LF0RD_0LB0RG_1RA1LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2491_15 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG1LD_0LE---_1LF1LF_0LB0RG_1RA1LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2491_16 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG1LD_0LE---_1RD1LF_0LB0RG_1RA1LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2491_19 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LB---_1LF1LA_1RA0RC_0LB0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [0] [1;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2491_20 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LB---_1LF1LA_1RA0RC_0LD0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [0] [1;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2491_21 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LB---_1LF1LF_1RA0RC_0LB0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [0] [1;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2491_22 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1RE---_0LF1LA_0RA1LB_0LB1RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B A [1] [0] [0;0;1;0] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
