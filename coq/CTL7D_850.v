(* CTL7D_850.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 850) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LD1RB_0LE0LD_1RE1LF_0LA1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RD1LB_0RE0RD_1LE1RF_0RA1LB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_01 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LA_1RE1RB_0LF---_1RA1RF_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1RA_1LE1LB_0RF---_1LA1LF_0RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_850_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RG1LA_0RF0RE_1LA---_1RA1RF_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LG1RA_0LF0LE_1RA---_1LA1LF_0LB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1RD_1LE1LD_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1LD_1RE1RD_0LB1RA_1RA---_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0RC_1RE---_1LF1LE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD0LC_1LE---_1RF1RE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LB_1RE0RC_0LC1RG_1LE---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LD0RB_1LE0LC_0RC1LG_1RE---_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_06 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LE0LD_0LB0LC_1RE0RF_1RA0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_0RE0RD_0RB0RC_1LE0LF_1LA0LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_07 : ~halts (TM_from_str "1RB0LG_1LC1LB_1LD0LC_1RE1RG_1RD0RF_1RA0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1RD0RC_1LE1LG_1LD0LF_1LA0RE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_08 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD0LC_1LE0RE_1LF0RB_1LA1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD0RC_1RE0LE_1RF0LB_1RA1RB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_09 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RE_1RF1LE_0LA1LD_1LF0RA_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0RD0LE_1LF1RE_0RA1RD_1RF0LA_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_10 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RA_1LE0LA_1RF0LA_1RD0RE_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LA_1RE0RA_1LF0RA_1LD0LE_0RD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_11 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RB_1LE1RC_1RF0LE_1LA0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LB_1RE1LC_1LF0RE_1RA0LD_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_12 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD1RB_0LE0RF_1LA0LD_1RE---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1LD1LB_0RE0LF_1RA0RD_1LE---_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_13 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RB_0RC1LE_0LA0LF_0RG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LB_0LC1RE_0RA0RF_0LG0RC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_14 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD1LC_1RA0LE_---0LF_0RC1LC_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD1RC_1LA0RE_---0RF_0LC1RC_0LD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_15 : ~halts (TM_from_str "1RB0LG_1RC1RD_1RD0RB_1LE1RC_0LA1LF_1LE0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1LD0LB_1RE1LC_0RA1RF_1RE0RE_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_16 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1RE_---0LE_1LF0LF_1LA0RA_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1LE_---0RE_1RF0RF_1RA0LA_0LE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_850_17 : ~halts (TM_from_str "1RB0RA_0LB0RC_1LD1RF_1LE---_1LF0LE_1RG0LC_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB0LC_1RD1LF_1RE---_1RF0RE_1LG0RC_1LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_18 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_1RD---_1RG1LB_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_1LD---_1LG1RB_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_19 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RF1LD_1LE1LG_1LB---_1RA0LB_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LF1RD_1RE1RG_1RB---_1LA0RB_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_20 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LC1LD_1RC0LE_1RF1LE_1RA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RC1RD_1LC0RE_1LF1RE_1LA0LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_21 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE0LD_1LC1LD_0RF0RA_0RG1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE0RD_1RC1RD_0LF0LA_0LG1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_22 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_1LE1LG_0LF1LB_1RA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_1RE1RG_0RF1RB_1LA1RG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_23 : ~halts (TM_from_str "1RB0RA_0LC1LE_0LE0LD_1LB1LF_1RA1RE_0LG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RE_0RE0RD_1RB1RF_1LA1LE_0RG1RC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_850_24 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RE_1LC1LE_---0LF_1RG1LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RB_1RD1LE_1RC1RE_---0RF_1LG1RF_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
