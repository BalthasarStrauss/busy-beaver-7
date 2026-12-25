(* CTL7D_587.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 587) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_00 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1LF_0RG1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1RF_0LG1RE_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_01 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1LF_0RG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1RF_0LG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_02 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1LF_0RG1LF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1RF_0LG1RF_1LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_03 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1LF_0RG1LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1RF_0LG1RG_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_04 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1LF_0RG1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1RF_0LG1RG_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_05 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1LF_0RG1LG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1RF_0LG1RG_1LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_06 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG0RD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG0LD_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_07 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG0RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG0LD_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_08 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG0RD_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG0LD_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_09 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG0RD_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG0LD_1LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_10 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LE_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RE_1RD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_11 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LE_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RE_1RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_12 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RE_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_13 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LE_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RE_1RF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_14 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RE_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_15 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RE_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_16 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RE_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_17 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LF_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RF_1RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_18 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RF_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_19 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LF_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RF_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_20 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RF_1LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_21 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RG_1RF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_22 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RG_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_23 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RG_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_587_24 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RG_1LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
