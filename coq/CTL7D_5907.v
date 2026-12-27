(* CTL7D_5907.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5907) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LB_0RE1RD_1LF1RA_1LC0LE_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD1RB_0LE1LD_1RF1LA_1RC0RE_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_01 : ~halts (TM_from_str "1RB---_1LC1LD_0LB1LA_0LG0RE_1RE1RF_1LB0RF_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0RB1RA_0RG0LE_1LE1LF_1RB0LF_1LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_02 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1LD_1LB0LD_0RF0RF_0RG0LE_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RA1RD_1RB0RD_0LF0LF_0LG0RE_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_03 : ~halts (TM_from_str "1RB---_1LC1RB_0LG1LD_1LE0LC_0RE0LF_0RA0LA_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG1RD_1RE0RC_0LE0RF_0LA0RA_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5907_04 : ~halts (TM_from_str "1RB---_1LC1RB_1RC1RD_1RF1LE_1LC0LE_0RG0LG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LC1LD_1LF1RE_1RC0RE_0LG0RG_0LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_05 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1LD_1LE0LE_1RF1LG_0RA0LD_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LE1RD_1RE0RE_1LF1RG_0LA0RD_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5907_06 : ~halts (TM_from_str "1RB---_1LC1RE_0RA1LD_1LE1LG_1RF1RB_1LD0RB_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LA1RD_1RE1RG_1LF1LB_1RD0LB_1RB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_07 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1RC_0RB1RE_1LF1RB_1RD0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD1LC_0LB1LE_1RF1LB_1LD0RF_1LA0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_08 : ~halts (TM_from_str "1RB---_1LC1RG_0RE0LD_0LC0LB_0LF0RG_1RF1LB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LE0RD_0RC0RB_0RF0LG_1LF1RB_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_09 : ~halts (TM_from_str "1RB---_1LC1RG_0RE0LD_0LC0LB_0LF0RG_1RF1RB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LE0RD_0RC0RB_0RF0LG_1LF1LB_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_10 : ~halts (TM_from_str "1RB---_1LC1RG_0RF1LD_1LE0LC_0LC0LE_1LG0RA_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LF1RD_1RE0RC_0RC0RE_1RG0LA_0LB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_11 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RB_1LG0LE_0LF1LE_0RF0RC_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LB_1RG0RE_0RF1RE_0LF0LC_0RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_12 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RE_1LE1RA_1RF1LE_1LF0LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LE_1RE1LA_1LF1RE_1RF0RD_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1LE_1RE0LD_0LF0RG_0LC0LF_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1RE_1LE0RD_0RF0LG_0RC0RF_0LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5907_14 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RB_1LE0RC_0LG0LF_0LE0RF_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LB_1RE0LC_0RG0RF_0RE0LF_0LB1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_15 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LB_1LE0LF_0RB0LD_0LG0RB_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RB_1RE0RF_0LB0RD_0RG0LB_1RE0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_16 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1LF_0RE1RB_0LF0RA_1LG0LE_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1RF_0LE1LB_0RF0LA_1RG0RE_0RC1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_17 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RA_1LF0LE_1RB0LD_0LG0RD_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LA_1RF0RE_1LB0RD_0RG0LD_0LE0LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5907_18 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_0RB0LG_1RF---_1LA0RD_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_0LB0RG_1LF---_1RA0LD_1RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_19 : ~halts (TM_from_str "1RB0LA_0RC1LC_0LD0RB_1LE0RE_1RG0LF_1LB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_0RD0LB_1RE0LE_1LG0RF_1RB0RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_20 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA1LF_0RE1LB_1RF1RC_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_1RA1RF_0LE1RB_1LF1LC_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_21 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LC_0RE1LE_0RF1LF_1LG0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RC_0LE1RE_0LF1RF_1RG0LB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5907_22 : ~halts (TM_from_str "1RB0LA_0RC1RC_1RD0RF_1LE1RD_0RA1LF_1RG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1LD0LF_1RE1LD_0LA1RF_1LG0RE_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_23 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0RA_0RB1LE_0RC1LF_1RB0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD0LA_0LB1RE_0LC1RF_1LB0RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5907_24 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RC0LD_1LE1LC_1RF1LA_1RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_0LC0RD_1RE1RC_1LF1RA_1LG0LE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
