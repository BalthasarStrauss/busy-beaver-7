(* CTL7D_2862.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2862) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_00 : ~halts (TM_from_str "1RB0RF_0LC1LC_0LD1LB_1RE0RG_1RD0RA_---1RD_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_0RD1RB_1LE0LG_1LD0LA_---1LD_0RC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_01 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA---_1LE0RA_1LF0LB_0LG0LE_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA---_1RE0LA_1RF0RB_0RG0RE_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2862_02 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA0LC_1RE1LB_1LF1RG_1LD0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA0RC_1LE1RB_1RF1LG_1RD0RF_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_03 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE0LC_1LD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE0RC_1RD---_1RG1LF_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_04 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LC_0LE1RA_1LC1LE_0RE0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RC_0RE1LA_1RC1RE_0LE0RF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_05 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD---_0LE1LF_1RF0RC_1RA0LG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD---_0RE1RF_1LF0LC_1LA0RG_1LE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2862_06 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0LD_1RE1LE_1RA0LC_0RG---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0RD_1LE1RE_1LA0RC_0LG---_1RD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_07 : ~halts (TM_from_str "1RB0RF_1LC---_1LF0LD_1RE0LC_1LD0RA_0LG1LF_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF0RD_1LE0RC_1RD0LA_0RG1RF_0LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA1LD_1LE0RB_1LF1LG_1RD0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA1RD_1RE0LB_1RF1RG_1LD0RD_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_09 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_0RB0LC_1RA1RF_1LC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LE0RD_0LB0RC_1LA1LF_1RC1RG_---0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LA1LA_1LC1RE_0RD0LG_0LE0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RA1RA_1RC1LE_0LD0RG_0RE0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LA1LA_1LC1RE_0RD0LG_0LE0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RA1RA_1RC1LE_0LD0RG_0RE0RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA1LD_1RE1LB_---0LA_1RG0LB_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LA1RD_1LE1RB_---0RA_1LG0RB_1LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_13 : ~halts (TM_from_str "1RB0RF_1LC1LD_0LG0RB_0LE0RE_1RF0LB_1RA---_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_0RG0LB_0RE0LE_1LF0RB_1LA---_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_14 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LF0LD_1LE1RG_1LB0LA_1RA1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0RF0RD_1RE1LG_1RB0RA_1LA1LE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LD_0LF0LA_1RA0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RD_0RF0RA_1LA0RG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0LG---_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0RG---_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RG---_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LG---_1RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_18 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD1LB_1LA1LC_0RA0RD_1RG0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD1RB_1RA1RC_0LA0LD_1LG0LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_19 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE1LD_0RE0LE_1RA0LC_1RC1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE1RD_0LE0RE_1LA0RC_1LC1LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2862_20 : ~halts (TM_from_str "1RB0RF_1RC---_1LC0RD_1RA0LE_1LD0LF_0LG1LE_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RC0LD_1LA0RE_1RD0RF_0RG1RE_0LB0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_21 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_1LE0LD_0LF1LE_1RG0LF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LE_1RE0RD_0RF1RE_1LG0RF_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2862_22 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD1RE_1LE0RG_0LF---_1RA0LC_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_0LD1LE_1RE0LG_0RF---_1LA0RC_0LB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_23 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD1RG_0LA1LE_0RA0RF_0LC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD1LG_0RA1RE_0LA0LF_0RC0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2862_24 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RG_1RE0LB_0RA1LE_1RD0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LG_1LE0RB_0LA1RE_1LD0RB_0LF---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
