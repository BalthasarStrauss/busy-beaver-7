(* CTL7D_1650.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1650) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1650_00 : ~halts (TM_from_str "1RB0RF_1RC---_0LD1RD_1LE1LD_1LF0LC_0RG1RA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0RD1LD_1RE1RD_1RF0RC_0LG1LA_0LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LC0RD_1RA0RE_1LD0LF_1RG0LE_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RC0LD_1LA0LE_1RD0RF_1LG0RE_1RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_02 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_1LE0LD_0LF0RG_1RG0LF_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LE_1RE0RD_0RF0LG_1LG0RF_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_03 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RG_1LE0LD_0LF1LE_1RG0LF_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LG_1RE0RD_0RF1RE_1LG0RF_1LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_04 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RG_1LE0RF_1LF0LE_0LA1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LG_1RE0LF_1RF0RE_0RA1RF_1LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1650_05 : ~halts (TM_from_str "1RB0RF_1RC0LB_1RD1RG_0LE0RA_0LB1LE_0LF1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1LD1LG_0RE0LA_0RB1RE_0RF1RC_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0LA_1LE0LG_1RA1LC_1LD0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0LD0RA_1RE0RG_1LA1RC_1RD0LC_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_07 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LA_1RE1RG_1LB0LB_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RA_1LE1LG_1RB0RB_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_08 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0RB_1LE0LF_1LB1LC_1RG1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0LB_1RE0RF_1RB1RC_1LG1LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_09 : ~halts (TM_from_str "1RB0RF_1RC0RB_1RD0RA_1LE0LD_1RC0LD_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1LD0LA_1RE0RD_1LC0RD_0LA1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_10 : ~halts (TM_from_str "1RB0RF_1RC0RD_0RD---_1LE0RA_1LF0LG_0LG0LE_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_0LD---_1RE0LA_1RF0RG_0RG0RE_1LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_11 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0RA_1LE0RE_1LB1LD_0LE0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD0LA_1RE0LE_1RB1RD_0RE0LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_12 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1LA_1LB1LE_0LD0LG_0LA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1RA_1RB1RE_0RD0RG_0RA1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_13 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_---1LE_1RC0LB_1RD0LG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LA_---1RE_1LC0RB_1LD0RG_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_14 : ~halts (TM_from_str "1RB0RF_1RC1RB_0RD1RG_1LD1LE_0LA0LE_0LG---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_0LD1LG_1RD1RE_0RA0RE_0RG---_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_15 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD---_1LE1RA_1LF0LE_1LG0LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD---_1RE1LA_1RF0RE_1RG0RF_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_16 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0LE_1LC0LF_0LD0LC_0RA1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD0RE_1RC0RF_0RD0RC_0LA1LF_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_17 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1RC0LE_1LF0RA_0LD1LE_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1LE0RD_1LC0RE_1RF0LA_0RD1RE_0LC1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_18 : ~halts (TM_from_str "1RB0RG_0LC0RA_---1RD_1LE0LE_1LF1LD_1RB1RE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_---1LD_1RE0RE_1RF1RD_1LB1LE_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_19 : ~halts (TM_from_str "1RB0RG_0LC1LF_0RD1LB_1RE1RA_0RF1RE_1LB1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RF_0LD1RB_1LE1LA_0LF1LE_1RB1RC_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_20 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RD1LC_1RA1LE_---0LF_0RG0LD_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LB_1LD1RC_1LA1RE_---0RF_0LG0RD_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1650_21 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LA1LD_0LC1LG_1RF0LF_---0RA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1RA1RD_0RC1RG_1LF0RF_---0LA_1LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_22 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LA_1RE0LD_1LC0RF_0RG1RA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0RA_1LE0RD_1RC0LF_0LG1LA_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_23 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD0RE_1LB1LF_1RA1RC_0LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_1RD0LE_1RB1RF_1LA1LC_0RG---_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1650_24 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RA_0LE---_1LB1LF_1LG1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LA_0RE---_1RB1RF_1RG1RE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
