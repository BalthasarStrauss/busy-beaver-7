(* CTL7D_4043.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4043) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_00 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1RD_1RE1RG_1LF0RC_0LB0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1RD1LD_1LE1LG_1RF0LC_0RB0RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_01 : ~halts (TM_from_str "1RB0RF_0LC1LD_---0RD_1LE0LA_0LF0RB_1RG0LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_---0LD_1RE0RA_0RF0LB_1LG0RG_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_02 : ~halts (TM_from_str "1RB0RF_0LC1LD_1LD1LB_1LE1LC_0RF0LB_0RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1RD1RB_1RE1RC_0LF0RB_0LG1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_03 : ~halts (TM_from_str "1RB0RF_0LC1LF_1LE0LD_1LB1RG_1LF---_1LG0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RF_1RE0RD_1RB1LG_1RF---_1RG0LG_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_04 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1LC_1LE1LF_0RA0LD_1RC0RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1RC_1RE1RF_0LA0RD_1LC0LG_1LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_05 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE0RF_1RB0LD_0LG0LD_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE0LF_1LB0RD_0RG0RD_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RD_1LE0LG_0LA0LF_1LC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LD_1RE0RG_0RA0RF_1RC0RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_07 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA---_1LE0LG_1RA0LD_1RD1RA_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA---_1RE0RG_1LA0RD_1LD1LA_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_08 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LA_0LE---_1RF1LF_1RA0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RD0RA_0RE---_1LF1RF_1LA0RG_0RF0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_09 : ~halts (TM_from_str "1RB0RF_0RC1LB_1LD1LF_1RE1LG_1LB0LA_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RB_1RD1RF_1LE1RG_1RB0RA_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_10 : ~halts (TM_from_str "1RB0RF_0RC1RA_1RD1LA_1RE1LD_1LC0LC_0RG0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1LD1RA_1LE1RD_1RC0RC_0LG0RE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_11 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0LF_1LB1LD_0RD0LC_1RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD0RF_1RB1RD_0LD0RC_1LG0RE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_12 : ~halts (TM_from_str "1RB0RF_1LB0RC_1RA1LD_0LC0LE_1LC1LG_0RB0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0LC_1LA1RD_0RC0RE_1RC1RG_0LB0RD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_13 : ~halts (TM_from_str "1RB0RF_1LC---_0LA0LD_1RE0LE_0RF1LG_0LG1RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RA0RD_1LE0RE_0LF1RG_0RG1LE_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_14 : ~halts (TM_from_str "1RB0RF_1LC0LA_---0LD_1RE0LG_0LF1LB_1LD1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---0RD_1LE0RG_0RF1RB_1RD1LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_15 : ~halts (TM_from_str "1RB0RF_1LC0LA_---1RD_1LE1LD_1RA0LB_0RG1LE_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_---1LD_1RE1RD_1LA0RB_0LG1RE_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4043_16 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RA1LD_1RE1LB_---1LF_1LA1RA_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LA1RD_1LE1RB_---1RF_1RA1LA_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_17 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LG_0RA1LB_1RG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RG_0LA1RB_1LG0RF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_18 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LC1LB_1LA0RD_0LG1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_0RC1RB_1RA0LD_0RG1LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_19 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LB---_0LC0RA_0RG0LD_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA1RD_1RB---_0RC0LA_0LG0RD_0RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_20 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LF0LD_0LE---_0LC0LB_1RG0LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RF0RD_0RE---_0RC0RB_1LG0RB_0LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_21 : ~halts (TM_from_str "1RB0RF_1LC1LC_0LD0LC_1RE0LB_0RA1RG_1LD---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_0RD0RC_1LE0RB_0LA1LG_1RD---_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_22 : ~halts (TM_from_str "1RB0RF_1LC1LC_0LD1LB_1RE0LG_0RA0RA_0RB1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_0RD1RB_1LE0RG_0LA0LA_0LB1LE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4043_23 : ~halts (TM_from_str "1RB0RF_1LC1LD_---0RD_0LE1LD_1RF1LA_0RG0LB_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_---0LD_0RE1RD_1LF1RA_0LG0RB_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4043_24 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LF1LD_1LE---_0LB1LD_1RA1RG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RF1RD_1RE---_0RB1RD_1LA1LG_0LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
