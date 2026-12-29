(* CTL7D_287.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 287) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_00 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_01 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_02 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_03 : ~halts (TM_from_str "1RB1RD_1RC0RD_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_04 : ~halts (TM_from_str "1RB1RD_1RC0RD_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_05 : ~halts (TM_from_str "1RB1RD_1RC0RD_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_08 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_09 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RA_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_10 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RA_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_11 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RA_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_12 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_13 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_14 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_15 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_16 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_17 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_18 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RD_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_19 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RD_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_20 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RD_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_21 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_22 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA1RC_1RE1LD_1LF0RC_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_0RA1LC_1LE1RD_1RF0LC_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_23 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA1RC_1RE1LD_1LF0RC_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_0RA1LC_1LE1RD_1RF0LC_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_287_24 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA1RC_1RE1LD_1LF0RC_---0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RF_0RA1LC_1LE1RD_1RF0LC_---0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
