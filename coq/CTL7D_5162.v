(* CTL7D_5162.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5162) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_00 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_1LF0LE_0LA1LD_0RA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_1RF0RE_0RA1RD_0LA0LD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_01 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD1RG_0LE1LE_0LA1LF_0RD0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1LD1LG_0RE1RE_0RA1RF_0LD0RE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_02 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD1RG_0LE1LE_1RF1LF_0LA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1LD1LG_0RE1RE_1LF1RF_0RA0RE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_03 : ~halts (TM_from_str "1RB0LB_0LC---_1LF1RD_1RE0RE_1LC1RG_0LA0LE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_1RF1LD_1LE0LE_1RC1LG_0RA0RE_1RE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_04 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD1RG_1LA1LE_1LF1LE_1LD0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD1LG_1RA1RE_1RF1RE_1RD0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_05 : ~halts (TM_from_str "1RB0LB_0RC1RE_1RD0LD_1LE0RC_1RG0LF_1LC1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LE_1LD0RD_1RE0LC_1LG0RF_1RC1LF_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_06 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0RA_0RE0LA_1RC1RF_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1RD0LA_0LE0RA_1LC1LF_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0LB0RG_0RA1RG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_0RB0LG_0LA1LG_0LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_08 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LD0RA_0RE0LB_1RC1RF_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1RD0LA_0LE0RB_1LC1LF_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_09 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LD0RA_0RE0LA_1RC1RF_0RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RD0LA_0LE0RA_1LC1LF_0LB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5162_10 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RA_1LE0RF_1LB0LE_0RG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD0LA_1RE0LF_1RB0RE_0LG---_1RA0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5162_11 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RA_1LE0RF_1LB0LE_1RG---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD0LA_1RE0LF_1RB0RE_1LG---_0LA0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_12 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RE_1RE0LE_1RF0LD_0RA0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LE_1LE0RE_1LF0RD_0LA0LE_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_13 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD---_0LE1LG_1RF0RG_0RA0LB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_0RD---_0RE1RG_1LF0LG_0LA0RB_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_14 : ~halts (TM_from_str "1RB0LC_0LA1LG_0RD1LC_1RE0LE_1LA1RF_1RD0RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RG_0LD1RC_1LE0RE_1RA1LF_1LD0LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5162_15 : ~halts (TM_from_str "1RB0LC_0LC1RA_1LA1LD_0RE0RF_0LE0LC_1LB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_1RA1RD_0LE0LF_0RE0RC_1RB1LG_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_16 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1LA_1LE0LD_0RB1LF_0LE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1RA_1RE0RD_0LB1RF_0RE1RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_17 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1LD_1RE1LG_1LF0RA_0LC1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RA1RD_1LE1RG_1RF0LA_0RC1RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_18 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_0RE0LA_0RF1RA_0LA1RG_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD1RC_0LE0RA_0LF1LA_0RA1LG_0LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5162_19 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1RB0LE_0LF1LA_0RA1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD---_1LB0RE_0RF1RA_0LA1RG_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_20 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RC_1LB0LF_0RD0RF_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LC_1RB0RF_0LD0LF_0LA0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_21 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RF_1LB0LF_0RD0RF_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LF_1RB0RF_0LD0LF_0LA0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_22 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LA_1RB0LA_1RF0RD_1RD0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD0RA_1LB0RA_1LF0LD_1LD0LG_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5162_23 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1LE1LF_1RF0RA_1LA0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1RE1RF_1LF0LA_1RA0LE_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5162_24 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LA_1LE0RC_1LC0LD_1RG1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD1RA_1RE0LC_1RC0RD_1LG1RC_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
