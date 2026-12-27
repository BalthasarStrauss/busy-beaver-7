(* CTL7D_4373.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4373) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_00 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LF1LD_1RE0LC_1RF1RB_0RG0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RF1RD_1LE0RC_1LF1LB_0LG0LC_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_01 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LG0RD_1LC1RE_1LF1RC_---1RC_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1RG0LD_1RC1LE_1RF1LC_---1LC_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_02 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RB1LD_0RE1LF_1LB1RE_0RG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LB1RD_0LE1RF_1RB1LE_0LG1RA_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_03 : ~halts (TM_from_str "1RB0LF_1LC1RF_---1LD_1LE0LG_1RA0LC_1RE0RA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_---1RD_1RE0RG_1LA0RC_1LE0LA_1RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_04 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD1RE_1LE0RG_1LF1RC_0LA1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD1LE_1RE0LG_1RF1LC_0RA1RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_05 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RA_1LE---_0LF1LE_1RG1LF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD1LA_1RE---_0RF1RE_1LG1RF_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_06 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RA_1LE---_0LG0RA_1RE1LF_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD1LA_1RE---_0RG0LA_1LE1RF_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RD_1RG1RE_1LF---_1LA0LA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LD_1LG1LE_1RF---_1RA0RA_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RD_1RG1RE_1LF---_1LA0LA_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LD_1LG1LE_1RF---_1RA0RA_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_09 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RB_1LA0LD_0LC0LA_1LC0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LB_1RA0RD_0RC0RA_1RC0RG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4373_10 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD---_0RE1LF_1LF0RA_1LA0RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD---_0LE1RF_1RF0LA_1RA0LG_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_11 : ~halts (TM_from_str "1RB0LG_0LC0RA_---0RD_0LE1RA_1LF1LB_1RD1LA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---0LD_0RE1LA_1RF1RB_1LD1RA_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_12 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RG_1LE0RA_0LA0RF_0LB0LF_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LG_1RE0LA_0RA0LF_0RB0RF_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_13 : ~halts (TM_from_str "1RB0LG_0RC1LG_1RD1RD_0RE0RF_1LF1RA_0LB---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1LD1LD_0LE0LF_1RF1LA_0RB---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_14 : ~halts (TM_from_str "1RB0LG_0RC1RA_0LD0RD_1LE0LF_1LA0RF_1LE1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0RD0LD_1RE0RF_1RA0LF_1RE1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_15 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LC1LD_0RE0LE_---0RF_1LC1LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RC1RD_0LE0RE_---0LF_1RC1RA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_16 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD1RB_1LE1LD_0RF1RD_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1LD1LB_1RE1RD_0LF1LD_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_17 : ~halts (TM_from_str "1RB0LG_1LC---_1LB0LD_1LE0LA_1RF1RE_1LD0RE_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RB0RD_1RE0RA_1LF1LE_1RD0LE_0LE0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4373_18 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LD0LC_1RE0LA_0RA1RF_1RE---_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1RD0RC_1LE0RA_0LA1LF_1LE---_0RE1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_19 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LE0LD_1LA1LE_1RF1LC_---0RB_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RE0RD_1RA1RE_1LF1RC_---0LB_0LF1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_20 : ~halts (TM_from_str "1RB0LG_1LC1LE_---0LD_1RE1LD_0RF0RD_1LG0LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_---0RD_1LE1RD_0LF0LD_1RG0RG_1RA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_21 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RB1LD_0RE1LF_1LB1RE_---1LA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LB1RD_0LE1RF_1RB1LE_---1RA_1RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_22 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD0LC_1RD0RE_1LC0RB_---1RA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD0RC_1LD0LE_1RC0LB_---1LA_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD0LC_1RE0LD_1RE0RF_1RA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD0RC_1LE0RD_1LE0LF_1LA1RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4373_24 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LD1RF_1RE1LB_0LC0RA_1RA0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RD1LF_1LE1RB_0RC0LA_1LA0LD_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
