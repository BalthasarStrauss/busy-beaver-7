(* CTL7D_4069.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4069) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LE0RA_---1LA_0RG0LG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RE0LA_---1RA_0LG0RG_0RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_01 : ~halts (TM_from_str "1RB0LA_1LC---_0LD0LC_0LE0LF_1RE0RF_1RG1RA_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_0RD0RC_0RE0RF_1LE0LF_1LG1LA_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_02 : ~halts (TM_from_str "1RB0LA_1LC---_0RD0LC_0RE0RG_1LF1RD_1LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_0LD0RC_0LE0LG_1RF1LD_1RG0RF_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_03 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RD1LB_1RE1RD_1LF0RC_1LC1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0LD1RB_1LE1LD_1RF0LC_1RC1RG_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_04 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE1LD_1RF0RG_1RA0RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE1RD_1LF0LG_1LA0LF_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LD0RD_1RE0LE_0RB0LF_1LA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0RD0LD_1LE0RE_0LB0RF_1RA1RG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RD0LD_1RA0LC_0RF1LD_0LC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LD0RD_1LA0RC_0LF1RD_0RC1LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_07 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RF0LD_1RE0LE_0RB1LG_0LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LF0RD_1LE0RE_0LB1RG_0RD1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_08 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RF0LD_1RE0LE_0RB1LG_0RA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LF0RD_1LE0RE_0LB1RG_0LA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_09 : ~halts (TM_from_str "1RB0LA_1RC0LC_0RD1RG_1RE0LF_0LF1RA_---0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RC_0LD1LG_1LE0RF_0RF1LA_---0RG_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_10 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RB_1LE0RF_1LB0LB_0RA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1LD0LB_1RE0LF_1RB0RB_0LA0LG_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4069_11 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_0RG0LE_0RF1LE_1LA0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_0LG0RE_0LF1RE_1RA0RB_---0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_12 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RF_1LG1LE_---1LF_1RB0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LF_1RG1RE_---1RF_1LB0RG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_13 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RE_---1LA_0RG1RA_1RE1LG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LE_---1RA_0LG1LA_1LE1RG_1LB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_14 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD0RF_0RF1LE_0LD0LB_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1RD0LF_0LF1RE_0RD0RB_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4069_15 : ~halts (TM_from_str "1RB0LA_1RC1RE_1RD1RF_1LE1RF_1RA1LE_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1LD1LF_1RE1LF_1LA1RE_---0LG_0LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4069_16 : ~halts (TM_from_str "1RB0LA_1RC1RF_0RD1RE_0LE0RB_1LA1RC_0LC0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_0LD1LE_0RE0LB_1RA1LC_0RC0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4069_17 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD1RG_0RE0LD_1LF0RB_1RE1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD1LG_0LE0RD_1RF0LB_1LE1LA_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_18 : ~halts (TM_from_str "1RB0LB_0LC0LB_1RC0RD_1LE0RF_1LA---_1LC0RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RB_1LC0LD_1RE0LF_1RA---_1RC0LG_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_19 : ~halts (TM_from_str "1RB0LB_0LC0LG_---1LD_0RE1LA_0LG0RF_1RE1LF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RG_---1RD_0LE1RA_0RG0LF_1LE1RF_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_20 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LC_0RE1RA_0RG0RF_0RC1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LD1RC_0LE1LA_0LG0LF_0LC1LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_21 : ~halts (TM_from_str "1RB0LB_0LC1LC_1LA1RD_1RE0RF_0RB---_0RA1RG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1RA1LD_1LE0LF_0LB---_0LA1LG_1RB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_22 : ~halts (TM_from_str "1RB0LB_0LC1RD_1LA1LC_1LF1RE_1RF0RD_1LC0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LD_1RA1RC_1RF1LE_1LF0LD_1RC0LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_23 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LD1RC_0LF1LE_0RE0RA_1RA0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LG_1RD1LC_0RF1RE_0LE0LA_1LA0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4069_24 : ~halts (TM_from_str "1RB0LB_0RC0LA_0LD---_1LE1RF_1RF1RE_1LA0RG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_0RD---_1RE1LF_1LF1LE_1RA0LG_1LD0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
