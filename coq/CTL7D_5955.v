(* CTL7D_5955.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5955) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_00 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD---_1LE1RA_0LE0LD_1LF0RA_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1LD---_1RE1LA_0RE0RD_1RF0LA_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_01 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1RE_1RA1RG_1LD0LF_0RD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD1LE_1LA1LG_1RD0RF_0LD1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_02 : ~halts (TM_from_str "1RB1LA_0LC0RA_1LD1RD_1LE---_0RB0LF_0LG0LE_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_1RD1LD_1RE---_0LB0RF_0RG0RE_0LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB0LD_0LE0LF_0RC1LD_0LA1LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB0RD_0RE0RF_0LC1RD_0RA1RG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA0LD_0LE0LG_0RF1LD_0RB1RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA0RD_0RE0RG_0LF1RD_0LB1LC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_05 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD0LB_1RE0LG_1RF0RA_1LA---_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD0RB_1LE0RG_1LF0LA_1RA---_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5955_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RB_0RB1RE_1RG1LF_1RE0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LB_0LB1LE_1LG1RF_1LE0RA_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_07 : ~halts (TM_from_str "1RB1LA_1RC1RG_1LD1RC_---0LE_0LF1LE_0RF0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_1RD1LC_---0RE_0RF1RE_0LF0RG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_08 : ~halts (TM_from_str "1RB1LB_0LC0LB_0RF1RD_1RE1RG_1LA0RA_0RD---_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_0LF1LD_1LE1LG_1RA0LA_0LD---_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_09 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RF_1LE1LD_0LG1LB_0RD1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1LF_1RE1RD_0RG1RB_0LD1LC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_10 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RB_1LA1RC_0LF---_1LF1LG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RE_1LD0LB_1RA1LC_0RF---_1RF1RG_0LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_11 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD1RF_1RE1LE_---0LF_1RG0LA_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD1LF_1LE1RE_---0RF_1LG0RA_1LC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_12 : ~halts (TM_from_str "1RB1LB_0RC1RC_1LD1RC_0LE1LF_---0RA_1RE1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LC_1RD1LC_0RE1RF_---0LA_1LE1RG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_13 : ~halts (TM_from_str "1RB1LB_1LA0LC_1LG1LD_0RE1RF_0RA0RF_1RD0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_1RG1RD_0LE1LF_0LA0LF_1LD0RA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_14 : ~halts (TM_from_str "1RB1LB_1LA0LC_1LG1LD_0RE1RF_1RB0RF_1RD0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_1RG1RD_0LE1LF_1LB0LF_1LD0RA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_15 : ~halts (TM_from_str "1RB1LB_1LC---_0RE1LD_0RA0LC_0RE1RF_1LF1RG_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_0LE1RD_0LA0RC_0LE1LF_1RF1LG_1LF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_16 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_0LD1RC_1LG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_0RD1LC_1RG0RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_17 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LG1RC_---0LD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_1RG1LC_---0RD_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_18 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LE0RD_0RE1RD_1LF0LA_1LA---_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_1RE0LD_0LE1LD_1RF0RA_1RA---_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_19 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA0LF_1RB0RF_0LC1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LE0RD_1RA0RF_1LB0LF_0RC1RG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5955_20 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LA1RD_0RG1RC_1LF0LA_0LC---_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1RA1LD_0LG1LC_1RF0RA_0RC---_1RC0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_21 : ~halts (TM_from_str "1RB1LB_1LC1LF_1LD0LD_0RE0LC_1LF0RA_1RF0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RF_1RD0RD_0LE0RC_1RF0LA_1LF0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_22 : ~halts (TM_from_str "1RB1LB_1LC1RE_---1LD_1LA1RA_1RF0LB_1LG0RE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_---1RD_1RA1LA_1LF0RB_1RG0LE_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_23 : ~halts (TM_from_str "1RB1LB_1LC1RE_---1LD_1LA1RE_1RF0LD_1LG0RE_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_---1RD_1RA1LE_1LF0RD_1RG0LE_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5955_24 : ~halts (TM_from_str "1RB1LB_1RC0LB_0RD1RC_1LE0LD_1LA1LF_0RG1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_0LD1LC_1RE0RD_1RA1RF_0LG1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
