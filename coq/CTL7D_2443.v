(* CTL7D_2443.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2443) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_00 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RF_1LE0LE_1RF0LD_0RC0RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LF_1RE0RE_1LF0RD_0LC0LG_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_01 : ~halts (TM_from_str "1RB0RG_0RC0LD_0RD0LF_1RE1RA_1LC0RF_1LE0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_0LD0RF_1LE1LA_1RC0LF_1RE0RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_02 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0LE_0RE0LC_1RA1LF_0LE0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD0RE_0LE0RC_1LA1RF_0RE0RC_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2443_03 : ~halts (TM_from_str "1RB0RG_1LB0RC_0LE0LD_1LC1LE_1RF1LD_1LG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0LC_0RE0RD_1RC1RE_1LF1RD_1RG1RC_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_04 : ~halts (TM_from_str "1RB0RG_1LC---_0LA0LD_1RE0LE_0RF1LA_1LC1RE_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RA0RD_1LE0RE_0LF1RA_1RC1LE_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LE0LD_1LE1LC_1RB1LF_0LA---_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RE0RD_1RE1RC_1LB1RF_0RA---_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_06 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RE0LD_1RA0LF_0LB0LF_1LD0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_0LE0RD_1LA0RF_0RB0RF_1RD0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_07 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LF1RD_0RC0LE_---1RC_0LA1LA_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1RF1LD_0LC0RE_---1LC_0RA1RA_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LE0LD_0RC0RF_1RF0LC_0LC1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1RE0RD_0LC0LF_1LF0RC_0RC1LA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RB0LD_1RE1LF_1RC0RA_0LC1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LB0RD_1LE1RF_1LC0LA_0RC1RC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0LC1LF_0RC1LB_1LD1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_0RC1RF_0LC1RB_1RD1LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_11 : ~halts (TM_from_str "1RB0RG_1LC0RG_---0LD_0LE0LB_1LF1LA_1LG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_---0RD_0RE0RB_1RF1RA_1RG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RF_0LF0LE_1LC1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LF_0RF0RE_1RC1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_13 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_0LB0RD_1RA1RF_0RA---_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_0RB0LD_1LA1LF_0LA---_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_14 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LC_1LA1LG_1RB0RF_1RE---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RC_1RA1RG_1LB0LF_1LE---_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_15 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1RC0LC_0RF0RF_1RA1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LB0RD_1LC0RC_0LF0LF_1LA1LB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_16 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_---1LE_0LA0LF_0LB0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_0RD0LA_---1RE_0RA0RF_0RB0RF_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_17 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD---_1RE1RA_1LF1LE_0RD0LF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD---_1LE1LA_1RF1RE_0LD0RF_0RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_18 : ~halts (TM_from_str "1RB0RG_1RC0RC_0LD0RF_1RG1LE_---1LA_1LA1LF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_0RD0LF_1LG1RE_---1RA_1RA1RF_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2443_19 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD0RA_1LB1LE_1RF0LD_0RA1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_0RD0LA_1RB1RE_1LF0RD_0LA1LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_20 : ~halts (TM_from_str "1RB0RG_1RC0RE_0RD---_1LA0LB_1LF1RA_1LD1LF_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_0LD---_1RA0RB_1RF1LA_1RD1RF_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_21 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LF_1LE1RD_0LF0LF_1RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RF_1RE1LD_0RF0RF_1LA0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_22 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD1RC_1LE0RA_1RF0LF_1LC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1LD1LC_1RE0LA_1LF0RF_1RC0RE_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_23 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RA_0LA0LE_0RG0RF_0LC1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LA_0RA0RE_0LG0LF_0RC1LC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2443_24 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD1LE_0LE---_1RE1LF_1RA0LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1LD1RE_0RE---_1LE1RF_1LA0RC_0LB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
