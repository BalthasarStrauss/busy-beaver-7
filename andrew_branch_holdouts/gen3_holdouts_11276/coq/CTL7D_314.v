(* CTL7D_314.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 314) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_00 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_01 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_02 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_03 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_04 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_05 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_07 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_08 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_11 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_12 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_13 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_14 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_15 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_16 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_17 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_18 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1LG0RC_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1RG0LC_1LA0RB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_19 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1RG0RC_1RA0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1LG0LC_1LA0RB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_20 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1RG0RC_1RA0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1LG0LC_1LA0RB_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_21 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1RG0RC_1RA0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1LG0LC_1LA0RB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_22 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1RG0RC_1RA0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1LG0LC_1LA0RB_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_23 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1RG0RC_1RA0LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1LG0LC_1LA0RB_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_314_24 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RE1LD_1LB1LD_1RG0RC_1RA0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1LE1RD_1RB1RD_1LG0LC_1LA0RB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
