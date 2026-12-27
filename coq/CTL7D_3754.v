(* CTL7D_3754.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3754) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3754_00 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RE_1RB0LE_0LF1RC_1RD0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LE_1LB0RE_0RF1LC_1LD0RA_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_01 : ~halts (TM_from_str "1RB1LC_1RC1LA_1RD1LA_1LC1RE_0LF0RD_---0LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RA_1LD1RA_1RC1LE_0RF0LD_---0RG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_02 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LD0LB_1LE0LE_1RF0LC_1RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LB_1RD0RB_1RE0RE_1LF0RC_1LG1LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_03 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LC1LF_---1RB_0RE1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RC1RF_---1LB_0LE1LG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_04 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_1LA0LE_0LG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_1RA0RE_0RG0RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3754_05 : ~halts (TM_from_str "1RB1LD_0LC1RA_1LA1LC_0LG0LE_---0RF_1RF0RA_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LA_1RA1RC_0RG0RE_---0LF_1LF0LA_1LB0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_06 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1LE0LA_0LA0LD_1RG0RE_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LF_1RE0RA_0RA0RD_1LG0LE_1LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3754_07 : ~halts (TM_from_str "1RB1LD_0RC0LD_0LD0RE_1LE1RF_0LF0RA_1RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_0RD0LE_1RE1LF_0RF0LA_1LA0RG_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3754_08 : ~halts (TM_from_str "1RB1LD_0RC0LF_0LD1RF_1RE1RG_1LF0RD_1RB0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0RD1LF_1LE1LG_1RF0LD_1LB0RA_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3754_09 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_1LE1LA_0LA0LD_1RG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1RD1LF_1RE1RA_0RA0RD_1LG0LC_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_10 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RF_0LB1LE_1LB0LA_1RG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD1LF_0RB1RE_1RB0RA_1LG0LA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_11 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LC0RD_1LA0LE_0LF---_1RD1LB_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1RC0LD_1RA0RE_0RF---_1LD1RB_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_12 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD0RD_1LE0LA_0RE1LF_1LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1RD0LD_1RE0RA_0LE1RF_1RA0RF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_13 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RE_0LE---_1LG0LF_1LA1LB_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1RD1LE_0RE---_1RG0RF_1RA1RB_0RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_14 : ~halts (TM_from_str "1RB1LD_1LB1RC_0RE0RD_1LE0LF_0RB0RF_0LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_0LE0LD_1RE0RF_0LB0LF_0RA0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_15 : ~halts (TM_from_str "1RB1LD_1LC---_1RG1RD_1LG0LE_1LD0RF_1RC1LA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1LG1LD_1RG0RE_1RD0LF_1LC1RA_0RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_16 : ~halts (TM_from_str "1RB1LD_1LC0LB_1RE1LD_0LB1LG_---0RF_1LC1RF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_1LE1RD_0RB1RG_---0LF_1RC1LF_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_17 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1LD_1RE0LA_1RG1RB_1LD1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1RD_1LE0RA_1LG1LB_1RD1LE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3754_18 : ~halts (TM_from_str "1RB1LD_1LC1LG_---0RA_1RE1LE_0LF0LD_0RG1LA_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_---0LA_1LE1RE_0RF0RD_0LG1RA_1LC1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_19 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_0LA1RB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_0RA1LB_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_20 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RD0RA_1RE1LD_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LD0LA_1LE1RD_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_21 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0RA_0LE1LD_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0LA_0RE1RD_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_22 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0RA_0LE1LD_1RF0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0LA_0RE1RD_1LF0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3754_23 : ~halts (TM_from_str "1RB1LD_1RC---_0LD0RF_1RE1LE_0RG0LA_0RC0RE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RD0LF_1LE1RE_0LG0RA_0LC0LE_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3754_24 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RF_1LE1LA_1RF0LB_---0RG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LF_1RE1RA_1LF0RB_---0LG_0RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
