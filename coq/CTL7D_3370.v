(* CTL7D_3370.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3370) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3370_00 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD0LC_0LE1RA_1RF0RG_1RE---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RD0RC_0RE1LA_1LF0LG_1LE---_0LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3370_01 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1LE_1RF0RC_1RC0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA1RE_1LF0LC_1LC0LA_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_02 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LB1RD_1RE0LB_0RA1RG_0RB---_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1RB1LD_1LE0RB_0LA1LG_0LB---_0LB0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_03 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD1RG_1RE0LD_1LB0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD1LG_1LE0RD_1RB0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_04 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RG_1RE0LD_1LA0LF_1LD0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0LG_1LE0RD_1RA0RF_1RD0LA_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_05 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RA_1LE0LD_1RA1LG_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LA_1RE0RD_1LA1RG_1LA0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3370_06 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD1RG_1LE1RD_1RA0LE_0LE1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD1LG_1RE1LD_1LA0RE_0RE1RF_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_07 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LD_1LE0LB_1LA0RC_1LG0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0RD_1RE0RB_1RA0LC_1RG0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_08 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LF_1RE0RG_1LA1RB_1RE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0RF_1LE0LG_1RA1LB_1LE0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_09 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD---_1RE0LD_1LA0RA_1RE0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD---_1LE0RD_1RA0LA_1LE0RG_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_10 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD1RC_0RE1LF_1LA0RB_---0LG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RB_1LD1LC_0LE1RF_1RA0LB_---0RG_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_11 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0LD_1RE0LC_1RF0RD_1LC0RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD0RD_1LE0RC_1LF0LD_1RC0LG_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_12 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LA_1LE1RA_0LF1LF_1LG1LE_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RA_1RE1LA_0RF1RF_1RG1RE_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_13 : ~halts (TM_from_str "1RB1LG_0RC0LA_1LC1RD_---1RE_0RB1RF_1RC0LB_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1RC1LD_---1LE_0LB1LF_1LC0RB_1LD1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_14 : ~halts (TM_from_str "1RB1LG_0RC0LC_0LD1RA_0RE0LD_1LD1LF_0LA---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_0RD1LA_0LE0RD_1RD1RF_0RA---_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_15 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD1RA_1LE0LD_0RG0RF_0RE1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD1LA_1RE0RD_0LG0LF_0LE1RC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_16 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1LF_1LE0LA_0RB0LF_1RB0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1RF_1RE0RA_0LB0RF_1LB0RD_0RD---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_17 : ~halts (TM_from_str "1RB1LG_0RC1LB_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RB_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_18 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LD0RD_1RE0LF_1RC0RD_0LB1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1RD0LD_1LE0RF_1LC0LD_0RB1RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_19 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RB1LD_1RE0LA_0LC0RB_0RD1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1LB1RD_1LE0RA_0RC0LB_0LD1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_20 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RD0LD_1LE1RE_0LF0RC_1LA1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0LD0RD_1RE1LE_0RF0LC_1RA1RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3370_21 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RF1LA_---1RE_0RB0RA_1RB0LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0LF1RA_---1LE_0LB0LA_1LB0RA_1LD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_22 : ~halts (TM_from_str "1RB1LG_1LC1LA_---0LD_1RE0LE_0RF1LC_1LA1RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_---0RD_1LE0RE_0LF1RC_1RA1LE_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_23 : ~halts (TM_from_str "1RB1LG_1LC1LA_1LA1RD_0RC1LE_---0LF_1RD0LD_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_1RA1LD_0LC1RE_---0RF_1LD0RD_0RF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3370_24 : ~halts (TM_from_str "1RB1LG_1LC1LC_0RE1RD_---1RC_1RF0RG_1LA1LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RC_0LE1LD_---1LC_1LF0LG_1RA1RA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
