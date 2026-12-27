(* CTL7D_3731.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3731) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_00 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RF_0LE0RG_0LA1LE_0RD---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_1RD1LF_0RE0LG_0RA1RE_0LD---_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_01 : ~halts (TM_from_str "1RB0LB_0RC0RF_1RD---_0LE0RB_1LG1LA_1LE1RF_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1LD---_0RE0LB_1RG1RA_1RE1LF_1LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_02 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RF_1LE0LG_0RC0LC_1RD0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LF_1RE0RG_0LC0RC_1LD0LF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_03 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD1RF_1RE0RG_1LF---_1LA0LF_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD1LF_1LE0LG_1RF---_1RA0RF_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_04 : ~halts (TM_from_str "1RB0LB_1LC0LA_0RD0LB_1RE1RD_0RF0RD_1LB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_0LD0RB_1LE1LD_0LF0LD_1RB1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_05 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LD0RA_0RE1LB_1RF0RF_1LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_0RD0LA_0LE1RB_1LF0LF_1RA1LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_06 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RA1LD_1RE0LF_1RA0RB_0LA1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1LA1RD_1LE0RF_1LA0LB_0RA1RG_1RF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LF_0RA0RC_1RE0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0LF0RD_1RA1RF_0LA0LC_1LE0RG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0RD_1RF1RC_1LC0RA_1LB1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA0LD_1LF1LC_1RC0LA_1RB1LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1LE1RA_0LC---_1RG0RA_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1RE1LA_0RC---_1LG0LA_0LE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1RD_---0RB_0LG0LF_1LA1RG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1LD_---0LB_0RG0RF_1RA1LG_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3731_11 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RD1LB_1RE1RD_1LF0RG_---0LA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LD1RB_1LE1LD_1RF0LG_---0RA_1RB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_12 : ~halts (TM_from_str "1RB0LB_1LC1RB_1LE0RD_1LF1RC_---1LD_1LA1LG_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_1RE0LD_1RF1LC_---1RD_1RA1RG_0RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_13 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_0LB1LB_0RG1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_0RB1RB_0LG1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_14 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0RE_1LF0RB_0RF0RG_1LA1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RB0LE_1RF0LB_0LF0LG_1RA1LF_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_15 : ~halts (TM_from_str "1RB0LB_1RC0LD_1RD---_1RE0RF_1LA0RA_0LC0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1LD---_1LE0LF_1RA0LA_0RC0RG_1RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_16 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LD0RF_1LD1LE_1LA0LF_1RE0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0RD0LF_1RD1RE_1RA0RF_1LE0LC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_17 : ~halts (TM_from_str "1RB0LB_1RC0RB_1LD0LE_0RG0LA_---1LF_1LG1LC_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LB_1RD0RE_0LG0RA_---1RF_1RG1RC_1RF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_18 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RF_1RA0LE_1RB0LD_1RA1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LF_1LA0RE_1LB0RD_1LA1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3731_19 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_1LE0LA_0RD0RF_1RF0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_1RE0RA_0LD0LF_1LF0RG_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_20 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_1RC0LA_1RE0RF_1RD1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_1LC0RA_1LE0LF_1LD1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_21 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0LE_0LA1LD_1RB1RA_0LG0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0RE_0RA1RD_1LB1LA_0RG0LE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_22 : ~halts (TM_from_str "1RB0LB_1RC1LG_0RD0RC_1LE0RF_0LE0LA_1LF0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_0LD0LC_1RE0LF_0RE0RA_1RF0RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_23 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RA0LE_0RC0LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LA0RE_0LC0RD_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3731_24 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LA---_1RE1LF_1LD0RG_1RA0LD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0RA---_1LE1RF_1RD0LG_1LA0RD_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
