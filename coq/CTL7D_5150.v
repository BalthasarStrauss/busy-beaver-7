(* CTL7D_5150.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5150) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_00 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB0LF_1LA1LE_1LF1LE_0LD0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB0RF_1RA1RE_1RF1RE_0RD0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0LA0LE_0LF1LD_1RB0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LA_0RA0RE_0RF1RD_1LB0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0LF0LE_0LF1LD_1RB0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LA_0RF0RE_0RF1RD_1LB0RA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5150_03 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1RF_0LE0RE_0RB1LC_---0RA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1LF_0RE0LE_0LB1RC_---0LA_1RA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_04 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LF1LD_0RE0RF_---1RF_1RA1LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RF1RD_0LE0LF_---1LF_1LA1RG_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_05 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LF1LD_0RE1LC_---1RF_1RA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RF1RD_0LE1RC_---1LF_1LA1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_06 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LF1LD_0RE1LE_---1RF_1RA1LG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RF1RD_0LE1RE_---1LF_1LA1RG_0RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_07 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LF1LD_0RE1LG_0LC1RF_1RA1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RF1RD_0LE1RG_0RC1LF_1LA1LC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_08 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LF1LD_0RE1LG_1RF0LD_1RA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RF1RD_0LE1RG_1LF0RD_1LA1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_09 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1RF_1LB0LC_1LD0LE_0LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD1LF_1RB0RC_1RD0RE_0RA1LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_10 : ~halts (TM_from_str "1RB0RA_1LC0RC_0LD0LC_1RE0RF_1RF1RG_0LA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_0RD0RC_1LE0LF_1LF1LG_0RA0LE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5150_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RE1LD_1RC0LE_0LD1LF_1RB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LE1RD_1LC0RE_0RD1RF_1LB0RG_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_12 : ~halts (TM_from_str "1RB0RB_0RC0RD_1LA0LF_1RE0RA_1LF0RG_0LC0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LD_1RA0RF_1LE0LA_1RF0LG_0RC0RE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_13 : ~halts (TM_from_str "1RB0RB_1LC0LB_1LD1LB_1RD1RE_0RG0RF_0RE1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RB_1RD1RB_1LD1LE_0LG0LF_0LE1LA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_14 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LG1LD_1LE0LA_1RA0LF_0RC---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0RG1RD_1RE0RA_1LA0RF_0LC---_1LA1RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_15 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_0LE0LG_1RF1LD_0RA---_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_0RE0RG_1LF1RD_0LA---_0RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_16 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LD1RA_0LE0LB_1RF0LF_0LC---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1RD1LA_0RE0RB_1LF0RF_0RC---_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5150_17 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RF1RD_1RE---_1LB0RF_1RG1LB_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RB_1LF1LD_1LE---_1RB0LF_1LG1RB_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_18 : ~halts (TM_from_str "1RB0RC_0LC0RA_0RD1LD_0LE1LE_1RF1LB_0RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_0LD1RD_0RE1RE_1LF1RB_0LG1RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_19 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD1RA_1LE1LA_0RA1LF_1LD---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_1LD1LA_1RE1RA_0LA1RF_1RD---_1RD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_20 : ~halts (TM_from_str "1RB0RC_1LC---_1LE1RD_1RF0LE_0LA1LD_0RC1RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RE1LD_1LF0RE_0RA1RD_0LC1LG_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_21 : ~halts (TM_from_str "1RB0RC_1LC0LD_0RF1LD_0LE0RE_0RB1LG_0RG1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_0LF1RD_0RE0LE_0LB1RG_0LG1LA_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_22 : ~halts (TM_from_str "1RB0RC_1LC0RC_0RF0LD_1LE1RB_1LB0RD_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_0LF0RD_1RE1LB_1RB0LD_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5150_23 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_0LE1RE_0RA1RF_1RG---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1LD0RB_0RE1LE_0LA1LF_1LG---_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5150_24 : ~halts (TM_from_str "1RB0RC_1LC1LE_1LD0LB_0RE0LA_0LG0RF_---1RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1RD0RB_0LE0RA_0RG0LF_---1LA_1RC1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
