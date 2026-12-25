(* CTL7D_244.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 244) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_00 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RE0LD_1RE1LB_1RA1RF_0RG1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LE0RD_1LE1RB_1LA1LF_0LG1LA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_01 : ~halts (TM_from_str "1RB0LB_1LC1LB_---0LD_0LE0LC_1LF1RG_1RF0RE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_---0RD_0RE0RC_1RF1LG_1LF0LE_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_02 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LA_---1LE_1RF0RA_1RG0RE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RA_---1RE_1LF0LA_1LG0LE_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_03 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD1LA_0RF0RE_1RD0RA_0LA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_1LD1RA_0LF0LE_1LD0LA_0RA1LG_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_04 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD1LA_0RG0RE_0LF0RA_0RC---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_1LD1RA_0LG0LE_0RF0LA_0LC---_0RA1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_05 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD1LA_1RF0RE_1RD0RA_0LG1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_1LD1RA_1LF0LE_1LD0LA_0RG1LG_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_244_06 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LD_0RE0LA_1RF1LE_1RA1RG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RD_0LE0RA_1LF1RE_1LA1LG_0LE0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_244_07 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LD_0RE0LA_1RF1LE_1RA1RG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RD_0LE0RA_1LF1RE_1LA1LG_0LE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_244_08 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LD_0RE0LA_1RF1LE_1RA1RG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RD_0LE0RA_1LF1RE_1LA1LG_1RF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_244_09 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LD_1RE0LA_1RA1RF_0RG0LE_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RD_1LE0RA_1LA1LF_0LG0RE_1LE1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_244_10 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LD_1RE0LA_1RA1RF_0RG0LE_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RD_1LE0RA_1LA1LF_0LG0RE_1LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_244_11 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LD_1RE0LA_1RA1RF_0RG0RG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RD_1LE0RA_1LA1LF_0LG0LG_1LE1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_244_12 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LD_1RE0LA_1RA1RF_0RG0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RD_1LE0RA_1LA1LF_0LG0LG_1LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_244_13 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LD_1RE0LA_1RA1RF_1LE0RG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RD_1LE0RA_1LA1LF_1RE0LG_1LE1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_14 : ~halts (TM_from_str "1RB0LB_1LC1LD_0LG1LA_0LF1RE_1RB1RD_---0RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_0RG1RA_0RF1LE_1LB1LD_---0LG_0LA1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_15 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RF1RA_1RC0LE_1RG0LB_0RG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_1LF1LA_1LC0RE_1LG0RB_0LG0LD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_16 : ~halts (TM_from_str "1RB0LB_1LC1LE_---1LD_1LA0LA_1RG1RF_1RD0RE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_---1RD_1RA0RA_1LG1LF_1LD0LE_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_17 : ~halts (TM_from_str "1RB0LB_1LC1LE_---1LD_1LA0LA_1RG1RF_1RE0RE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_---1RD_1RA0RA_1LG1LF_1LE0LE_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_18 : ~halts (TM_from_str "1RB0LB_1LC1LE_---1LD_1LA1LG_0RA1RF_1LA1RE_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_---1RD_1RA1RG_0LA1LF_1RA1LE_0RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_19 : ~halts (TM_from_str "1RB0LB_1LC1LE_---1LD_1LA1LG_0RA1RF_1LA1RE_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_---1RD_1RA1RG_0LA1LF_1RA1LE_0RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_20 : ~halts (TM_from_str "1RB0LB_1LC1LE_---1LD_1LA1LG_0RA1RF_1LA1RE_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_---1RD_1RA1RG_0LA1LF_1RA1LE_1LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_21 : ~halts (TM_from_str "1RB0LB_1LC1LE_---1LD_1LA1LG_0RA1RF_1LA1RE_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_---1RD_1RA1RG_0LA1LF_1RA1LE_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_22 : ~halts (TM_from_str "1RB0LB_1LC1LE_0LA0LD_0RA1RD_1LC0RF_---1RG_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_0RA0RD_0LA1LD_1RC0LF_---1LG_0LE1RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_244_23 : ~halts (TM_from_str "1RB0LB_1LC1LE_0LA0LD_0RA1RD_1LC0RF_---1RG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_0RA0RD_0LA1LD_1RC0LF_---1LG_0LE1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_244_24 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LA1LD_1LB1RE_0LB0RF_0RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_1RA1RD_1RB1LE_0RB0LF_0LG1RF_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
