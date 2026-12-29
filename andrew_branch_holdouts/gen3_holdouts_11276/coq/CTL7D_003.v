(* CTL7D_003.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0LG_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0RG_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0RA_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0LA_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0RB_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0LB_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_03 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0RB_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0LB_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0RC_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0LC_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_05 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0RC_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0LC_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0RD_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0LD_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_07 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0RE_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0LE_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_08 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0RE_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0LE_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_09 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0RF_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0LF_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_10 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0RF_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0LF_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_11 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0RG_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0LG_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_12 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF0RG_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF0LG_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_13 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LA_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RA_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_14 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LB_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RB_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_15 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LB_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RB_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_16 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LC_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RC_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_17 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LC_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RC_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_18 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LD_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RD_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_19 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LD_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RD_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_20 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LE_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RE_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_21 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LE_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RE_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_22 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LF_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RF_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_23 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LF_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RF_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_003_24 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LG_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RG_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
