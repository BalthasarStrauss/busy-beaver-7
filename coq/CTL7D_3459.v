(* CTL7D_3459.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3459) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_00 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RF_1LE0LD_1LF1LE_0RG0LD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LF_1RE0RD_1RF1RE_0LG0RD_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_01 : ~halts (TM_from_str "1RB1RF_0RC0LG_0LD0RA_1LE1RF_1LB0LB_0RD0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RG_0RD0LA_1RE1LF_1RB0RB_0LD0LE_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_02 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1LD_1LE0LC_1LG1LF_1LC0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1RD_1RE0RC_1RG1RF_1RC0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_03 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0RD_1LE0LG_0LE0LA_0LD---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD0LD_1RE0RG_0RE0RA_0RD---_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_04 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0LD_0LE0LC_1RE0RF_1LC1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD0RD_0RE0RC_1LE0LF_1RC1LA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_05 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RF0RD_1RE1RB_1LA---_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1LC_1LF0LD_1LE1LB_1RA---_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_06 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_0RE0LA_1RE0RB_0RA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_0LE0RA_1LE0LB_0LA0LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_07 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RA0RC_1LB1LB_0RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD0RB_1LA0LC_1RB1RB_0LG---_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_1LE1LG_1RE0RF_1RB0LD_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---1RD_1RE1RG_1LE0LF_1LB0RD_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE1LD_0LC1RB_1RD0RF_1RG0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE1RD_0RC1LB_1LD0LF_1LG0RB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB1LD_1RE0LC_0LE1LA_---0RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB1RD_1LE0RC_0RE1RA_---0LG_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3459_11 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RD0LD_1RA0LE_0RA0LA_0LE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_0LD0RD_1LA0RE_0LA0RA_0RE1LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_0RG1LE_1LB0LE_0RC1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_0LG1RE_1RB0RE_0LC1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_13 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA1RD_1LD0LB_1RA1RG_0RE1RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0LA1LD_1RD0RB_1LA1LG_0LE1LD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_1LE1LD_1LA0RF_0RG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RD0RC_1RE1RD_1RA0LF_0LG1LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_15 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0LG---_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0RG---_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_16 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LA0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_17 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LC_1RE0LD_0RA1RA_1RG1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RC_1LE0RD_0LA1LA_1LG1LB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_18 : ~halts (TM_from_str "1RB1RF_1LC1RF_0RC0LD_0LE1LG_1LA1LE_0RA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_0LC0RD_0RE1RG_1RA1RE_0LA1LA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_19 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0LA_1RE1RG_1RF0LA_1LG---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0RA_1LE1LG_1LF0RA_1RG---_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_20 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1LA_1LB0LA_0LD1LF_1LG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD1RA_1RB0RA_0RD1RF_1RG0LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3459_21 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD0LB_1RE1LA_1LF1RG_1LD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_0LD0RB_1LE1RA_1RF1LG_1RD0RF_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_22 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_23 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB---_1LG1LE_1RA1LA_0RA0RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB---_1RG1RE_1LA1RA_0LA0LG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3459_24 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RB_1LE0LE_1LF0LD_1RF0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LB_1RE0RE_1RF0RD_1LF0LA_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
