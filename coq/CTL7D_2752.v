(* CTL7D_2752.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2752) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_00 : ~halts (TM_from_str "1RB0RG_0LC---_1LE1RD_0RC0RG_1LF0LF_1RD0LE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RE1LD_0LC0LG_1RF0RF_1LD0RE_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_01 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LD1LC_1LE0LB_0LF0LD_1LA---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1RD1RC_1RE0RB_0RF0RD_1RA---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_02 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA0RD_1LE0LC_1LF1RF_1LB0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1LA0LD_1RE0RC_1RF1LF_1RB0RE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_03 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RE0LD_1LC1LF_0RF0RA_1LC1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1LE0RD_1RC1RF_0LF0LA_1RC1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_04 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LD1LB_1LE1LC_0RF0LB_---1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RD1RB_1RE1RC_0LF0RB_---1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_05 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_1LE1RF_1RD0LB_0RA0LG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD---_1RE1LF_1LD0RB_0LA0RG_1RD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2752_06 : ~halts (TM_from_str "1RB0RG_0RC1LE_0LD1RF_1LB1LA_1LD0LE_---1RE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_0RD1LF_1RB1RA_1RD0RE_---1LE_1LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_07 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD0LF_0RE0LF_0LA1RA_1RD1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_1RD0RF_0LE0RF_0RA1LA_1LD1RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_08 : ~halts (TM_from_str "1RB0RG_1LB1RC_---0RD_1RE0LE_1RF1LA_1LG0LC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_---0LD_1LE0RE_1LF1RA_1RG0RC_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_09 : ~halts (TM_from_str "1RB0RG_1LC---_0LB1LD_1LE1LG_1RF1LB_1RA0RF_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RB1RD_1RE1RG_1LF1RB_1LA0LF_0RD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_10 : ~halts (TM_from_str "1RB0RG_1LC---_0RE0LD_1RE0LC_0LF0RA_1LG1RG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LE0RD_1LE0RC_0RF0LA_1RG1LG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_11 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1RC0LF_1RA1RE_0LG1LG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LE0RD_1LC0RF_1LA1LE_0RG1RG_1RE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_12 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LF1RD_0RC1LE_---1LA_0LA1RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1RF1LD_0LC1RE_---1RA_0RA1LD_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF1LD_1RE0LA_---0LF_1RA1LC_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RF1RD_1LE0RA_---0RF_1LA1RC_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE0RD_---1RE_1LF0LE_1LG0LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE0LD_---1LE_1RF0RE_1RG0RC_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_15 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LE1LD_1LA1LE_0RA1LF_0LC0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RE1RD_1RA1RE_0LA1RF_0RC0RD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_16 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_0LC0LA_1LF1RF_0RA0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LE0RD_0RC0RA_1RF1LF_0LA0RF_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_17 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LF0LD_1RA0LF_0RC1RD_1RD0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RF0RD_1LA0RF_0LC1LD_1LD0RD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_18 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE1LF_0RC0LD_0LC0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LA0RD_0RE1RF_0LC0RD_0RC0RB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_19 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_1RF1RF_1RA0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_1LF1LF_1LA0RA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_20 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_1RB0LE_1RD1RC_1RA0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF1RD_1LB0RE_1LD1LC_1LA0RF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_21 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD1LB_1RD0RE_1RA0LB_---0LG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD1RB_1LD0LE_1LA0RB_---0RG_0RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_22 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0RB0LC_1RA1RB_1RE0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_0LB0RC_1LA1LB_1LE0RF_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_23 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LF1LA_---0LE_1LC0LE_1RG1LB_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1RF1RA_---0RE_1RC0RE_1LG1RB_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2752_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_1RD0RE_0RF1LF_1LA---_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_1LD0LE_0LF1RF_1RA---_0RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
