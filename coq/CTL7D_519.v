(* CTL7D_519.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 519) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_00 : ~halts (TM_from_str "1RB0RA_1RC0LB_0LD0RF_1LE1LD_0RF1RB_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RB_0RD0LF_1RE1RD_0LF1LB_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_01 : ~halts (TM_from_str "1RB0RA_1RC0LB_0LD0RF_1LE1LD_0RF1RB_1LG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RB_0RD0LF_1RE1RD_0LF1LB_1RG1LF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_02 : ~halts (TM_from_str "1RB0RA_1RC0LB_0LD0RG_1LE1LD_0RF1RB_0RA1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RB_0RD0LG_1RE1RD_0LF1LB_0LA1LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_03 : ~halts (TM_from_str "1RB0RA_1RC0LB_0LD0RG_1LE1LD_0RF1RB_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RB_0RD0LG_1RE1RD_0LF1LB_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_04 : ~halts (TM_from_str "1RB0RA_1RC0LB_0RD0LG_1LE---_1LF0LD_1RG0LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RB_0LD0RG_1RE---_1RF0RD_1LG0RE_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_05 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD1RG_1LE0LD_0LF0LE_1RF0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD1LG_1RE0RD_0RF0RE_1LF0LC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_06 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LD1RF_1RA1LE_1LD0LB_1RB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_0RD1LF_1LA1RE_1RD0RB_1LB0LG_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_07 : ~halts (TM_from_str "1RB0RA_1RC0LD_0RD0LB_0LE0RG_0LF1LD_1LG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_0LD0RB_0RE0LG_0RF1RD_1RG1RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_08 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD0LC_1RE1LB_0LA1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD0RC_1LE1RB_0RA1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_09 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD0LC_1RE1LB_0LF1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD0RC_1LE1RB_0RF1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_10 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD0LC_1RE1LB_0RD1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD0RC_1LE1RB_0LD1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_11 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD0LC_1RE1LB_1RC1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD0RC_1LE1RB_1LC1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_12 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD0RA_1LE0LB_0LF1LB_0LG0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD0LA_1RE0RB_0RF1RB_0RG0RF_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_13 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD0RA_1LE0LB_0LF1LB_0LG0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD0LA_1RE0RB_0RF1RB_0RG0LD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_14 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD0RG_1LB1LE_0LC0LF_0RA---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD0LG_1RB1RE_0RC0RF_0LA---_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_15 : ~halts (TM_from_str "1RB0RA_1RC0LD_1RD1LA_0LE1LE_1LE0LF_0LG1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1LD1RA_0RE1RE_1RE0RF_0RG1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_16 : ~halts (TM_from_str "1RB0RA_1RC0LD_1RD1LA_1LE1LG_0LF1LE_1RA---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1LD1RA_1RE1RG_0RF1RE_1LA---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_17 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LD1LG_1LD1LB_1LF1LD_1RA---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_0RD1RG_1RD1RB_1RF1RD_1LA---_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_519_18 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0LB_1RA0LC_0LG0RF_1RA---_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_1RD0RB_1LA0RC_0RG0LF_1LA---_1LC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_19 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD1LA_0LE1LD_1RA1LF_---1LG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_0RD1RA_0RE1RD_1LA1RF_---1RG_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_20 : ~halts (TM_from_str "1RB0RA_1RC0LF_0RD0LB_1RE1RD_1RF0LA_1LC1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_0LD0RB_1LE1LD_1LF0RA_1RC1LG_1RB---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_21 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1RE_1LB1LD_---0RF_1LC1RG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1LE_1RB1RD_---0LF_1RC1LG_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_22 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD0RE_0RF1LC_---0LC_1RA1RG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD0LE_0LF1RC_---0RC_1LA1LG_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_519_23 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD0RB_0LF0LE_1LC0LB_0RA---_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1RD0LB_0RF0RE_1RC0RB_0LA---_1RE1LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_519_24 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RB_0LE0LA_0LG0LF_1RC1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1LB_0RE0RA_0RG0RF_1LC1RC_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
