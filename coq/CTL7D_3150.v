(* CTL7D_3150.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3150) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_---1LE_1LG1LF_0RA0LC_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_---1RE_1RG1RF_0LA0RC_0RF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1LC_---1LA_1RF1LC_1LG0LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1RC_---1RA_1LF1RC_1RG0RD_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RA_0LE1LD_1RF1LC_1LB1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LA_0RE1RD_1LF1RC_1RB1LF_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_1LA1RE_1RE0RC_---0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0LA_1RA1LE_1LE0LC_---0RG_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_04 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD0LG_1LA1RA_1LF0LA_0RC1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD0RG_1RA1LA_1RF0RA_0LC1RF_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RF_0RA1LD_1LB1LE_1RG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LF_0LA1RD_1RB1RE_1LG0RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_06 : ~halts (TM_from_str "1RB0LF_0LB1LC_0LD1LC_1RE0LE_1RA1LG_1RE0RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1RC_0RD1RC_1LE0RE_1LA1RG_1LE0LF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_07 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RE_1RA0LD_1LA0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_0LD---_1RE1LE_1LA0RD_1RA0LG_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_08 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LF1LD_1RE1LG_1RB0RC_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RF1RD_1LE1RG_1LB0LC_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LA_0LE1RG_1RC---_1RA0LA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RA_0RE1LG_1LC---_1LA0RA_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_10 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD---_1RE1LE_1LD0LF_1LA0LA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD---_1LE1RE_1RD0RF_1RA0RA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_11 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RD_0RE1LA_1LF---_1LA0LA_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD0LD_0LE1RA_1RF---_1RA0RA_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_12 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RD_0RE1LG_1LF---_1LA0LA_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD0LD_0LE1RG_1RF---_1RA0RA_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_13 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD0LC_1LE0RF_0RF1RC_1LA1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD0RC_1RE0LF_0LF1LC_1RA1LD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3150_14 : ~halts (TM_from_str "1RB0LF_0RC1LC_1RD0LA_1LE0RB_---0LC_1LB0LG_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_1LD0RA_1RE0LB_---0RC_1RB0RG_0RE1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_15 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD---_1LB0RG_1LA0LF_1LG0LB_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD---_1RB0LG_1RA0RF_1RG0RB_1LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_16 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LC0RD_0LE0RA_1LA0RC_1LG0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RC0LD_0RE0LA_1RA0LC_1RG0LG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_17 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LD0RD_0LE0RA_1LA1LA_1LG1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RD0LD_0RE0LA_1RA1RA_1RG1LG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3150_18 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD0RG_1RE0LB_1RF0RA_1LA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1LD0LG_1LE0RB_1LF0LA_1RA0RF_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_19 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD1RD_1RB---_1LF1RG_1RA1LA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD1LD_1LB---_1RF1LG_1LA1RA_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_20 : ~halts (TM_from_str "1RB0LF_1LB1LC_0RD1RG_---1LE_1LF0RC_1LA1LG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1RC_0LD1LG_---1RE_1RF0LC_1RA1RG_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_21 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RG0RD_1LE1RB_1LA---_1RG0LA_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0LG0LD_1RE1LB_1RA---_1LG0RA_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_22 : ~halts (TM_from_str "1RB0LF_1LC0LE_0LD1LC_1RA0LA_0LA0RD_1LG0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0RD1RC_1LA0RA_0RA0LD_1RG0LB_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_23 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RB1LD_1RE0LA_1LG1RA_---0RD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1LB1RD_1LE0RA_1RG1LA_---0LD_0RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3150_24 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_0LE0LG_1RA0LE_0RG0LB_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1RD_0RE0RG_1LA0RE_0LG0RB_1RA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
