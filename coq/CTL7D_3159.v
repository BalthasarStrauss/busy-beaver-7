(* CTL7D_3159.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3159) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_00 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LD0LD_1LE0LF_1RA1LE_1LG1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0RD0RD_1RE0RF_1LA1RE_1RG1RC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_01 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LA1RB_---0LE_1RF0LF_0RG1LD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1RA1LB_---0RE_1LF0RF_0LG1RD_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3159_02 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD0LC_0RB1LB_1RF0LG_0LA0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1RD0RC_0LB1RB_1LF0RG_0RA0LA_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LF_1RA1RG_1RC0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA1RF_1LA1LG_1LC0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RD0LC_1LE0RB_1RB1RF_---1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LD0RC_1RE0LB_1LB1LF_---1RG_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_05 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_1LG0RF_---0RC_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_1RG0LF_---0LC_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_06 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_1LG0RF_---0RC_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_1RG0LF_---0LC_1LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3159_07 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LD0LC_1LE0RF_1RD0LG_---0RA_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1RD0RC_1RE0LF_1LD0RG_---0LA_0RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3159_08 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_1LB1LD_0RA0RF_1RE0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_1RB1RD_0LA0LF_1LE0LC_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_09 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RG_1LE1RA_0LF1LE_0RB0LF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LG_1RE1LA_0RF1RE_0LB0RF_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_10 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD0LB_1LE1LG_1LF1RG_0RC0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_0LD0RB_1RE1RG_1RF1LG_0LC0RB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_11 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB1RA_1RE0LD_1RF0RG_0LG---_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RB1LA_1LE0RD_1LF0LG_0RG---_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_12 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD1RG_0LA---_1LF1RC_1LB0LB_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD1LG_0RA---_1RF1LC_1RB0RB_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_13 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0LE_1LB0LC_1LB1RF_0RA---_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0RE_1RB0RC_1RB1LF_0LA---_0RC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_14 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0LA_1RA0LE_1RF0LD_1RA0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0RA_1LA0RE_1LF0RD_1LA0LC_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_15 : ~halts (TM_from_str "1RB0RE_1RC1RE_0LD0RD_1LA1LC_1LF1RG_---0RA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_0RD0LD_1RA1RC_1RF1LG_---0LA_1RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_16 : ~halts (TM_from_str "1RB0RF_0LB1LC_1RD0RF_1RG1LE_---0LF_1RD0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1RC_1LD0LF_1LG1RE_---0RF_1LD0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3159_17 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA1LC_0LE1RD_1RA0LA_1RE0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA1RC_0RE1LD_1LA0RA_1LE0LG_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_18 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE0LD_1RC0RE_1LF0RA_0LC0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE0RD_1LC0LE_1RF0LA_0RC0RD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_19 : ~halts (TM_from_str "1RB0RF_0LC1LE_1LG1LD_0LE0LC_1RE0RA_1LC1RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_1RG1RD_0RE0RC_1LE0LA_1RC1LF_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_20 : ~halts (TM_from_str "1RB0RF_0LC1RD_0RE1LA_1RC1RG_0LF0RD_1LC0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_0LE1RA_1LC1LG_0RF0LD_1RC0RA_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_21 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LD_1RB0LG_0LA1LE_1RA0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0RD1RD_1LB0RG_0RA1RE_1LA0RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_22 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0LA_1RE0LF_0RC1RC_1RG0LD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0RA_1LE0RF_0LC1LC_1LG0RD_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3159_23 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD1RE_1LB0LC_0RB1RA_0RB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_1RD1LE_1RB0RC_0LB1LA_0LB0LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3159_24 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD---_1RE1LB_1LF0LA_1RD1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD---_1LE1RB_1RF0RA_1LD1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
