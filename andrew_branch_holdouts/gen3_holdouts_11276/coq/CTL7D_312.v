(* CTL7D_312.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 312) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_00 : ~halts (TM_from_str "1RB1RF_0RC1RB_0LD1RF_1LE---_0RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_0RD1LF_1RE---_0LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_01 : ~halts (TM_from_str "1RB1RF_0RC1RB_0LD1RF_1LE---_1RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_0RD1LF_1RE---_1LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_02 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_03 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_04 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_05 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_07 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_08 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_11 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_12 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_13 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_14 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_15 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_16 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_17 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_18 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_19 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_20 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_21 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_22 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0LG0RC_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0RG0LC_1LA0RB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_23 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_312_24 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_0RG0RC_1RA0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_0LG0LC_1LA0RB_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
