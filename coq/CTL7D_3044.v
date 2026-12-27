(* CTL7D_3044.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3044) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3044_00 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA0LB_1RE1LB_1LF1RF_0RC0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1LA0RB_1LE1RB_1RF1LF_0LC0RA_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3044_01 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RE0LD_0LE0LG_1LB0RF_0RC0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_1LE0RD_0RE0RG_1RB0LF_0LC0LF_0RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_02 : ~halts (TM_from_str "1RB0RD_1LC1LB_1RA0LB_1RE0RF_1RA0RC_1LF0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1LA0RB_1LE0LF_1LA0LC_1RF0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_03 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RF1LD_1LE0LB_0RB1RB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LF1RD_1RE0RB_0LB1LB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_04 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LD0LB_1RA0LC_1LF0RA_0RC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1RD0RB_1LA0RC_1RF0LA_0LC1RG_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_05 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LD0LB_0RE0LD_0RF---_1LB1RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RD0RB_0LE0RD_0LF---_1RB1LG_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_06 : ~halts (TM_from_str "1RB0RD_1LC1LG_1LA1RA_1RE0LE_0RF1LG_1LC0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1RA1LA_1LE0RE_0LF1RG_1RC0RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_07 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LE1RA_1LA---_1RG0LF_1RE0LE_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_1RE1LA_1RA---_1LG0RF_1LE0RE_1RE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_08 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD1RC_1RA1LB_0RG1LF_0LA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD1LC_1LA1RB_0LG1RF_0RA0RD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_09 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD0LB_0RE0LB_0RF0RG_0RB1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD0RB_0LE0RB_0LF0LG_0LB1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_10 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA0LD_1LE0RB_0LC0LB_1RG1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1LA0RD_1RE0LB_0RC0RB_1LG1RF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_11 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LB_1RE0LC_1RF0LF_1RA1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RB_1LE0RC_1LF0RF_1LA1LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3044_12 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LE1LD_0LB0LD_0LF---_1RA0RF_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RE1RD_0RB0RD_0RF---_1LA0LF_0LE1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_13 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RG_0LE0LD_0LF0LC_1RF0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LG_0RE0RD_0RF0RC_1LF0LA_0LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_14 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD0RF_1RA1LE_1RA0LB_0LA1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_1RD0LF_1LA1RE_1LA0RB_0RA1LG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_15 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RA_0LE1RE_0LA1RF_0LF0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LA_0RE1LE_0RA1LF_0RF0LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_16 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LA1LD_0RD1RE_0RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_1RA1RD_0LD1LE_0LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_17 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD1RF_1RA0LE_1LD0LD_1RG---_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD1LF_1LA0RE_1RD0RD_1LG---_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_18 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD1RF_1RA0LE_1LD0LD_1RG---_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD1LF_1LA0RE_1RD0RD_1LG---_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_19 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD1RG_1LE0RE_0LF1LF_1RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD1LG_1RE0LE_0RF1RF_1LA0RE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3044_20 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1LE_1RA0LC_1LC0LD_1RD1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD1RE_1LA0RC_1RC0RD_1LD1LG_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_21 : ~halts (TM_from_str "1RB0RE_0LC0LE_---1RD_1LE0LA_1RG1LF_0LD1LB_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RE_---1LD_1RE0RA_1LG1RF_0RD1RB_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_22 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LB_1RA0RG_1LA1RF_1RD1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RC_1RD1RB_1LA0LG_1RA1LF_1LD1LF_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_23 : ~halts (TM_from_str "1RB0RE_0LC1LG_0LE1LD_1RA0LB_1RC1RF_1RD---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RG_0RE1RD_1LA0RB_1LC1LF_1LD---_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3044_24 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RB_0LE1LA_1RC0LD_1LE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1LB_0RE1RA_1LC0RD_1RE1LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
