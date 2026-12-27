(* CTL7D_5611.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5611) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_00 : ~halts (TM_from_str "1RB0LF_0RC1RC_0RD1RE_1LD1LA_---1RA_1RG0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_0LD1LE_1RD1RA_---1LA_1LG0RG_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_01 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD1LA_0RE---_1LA0RA_1LG1LF_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_0LD1RA_0LE---_1RA0LA_1RG1RF_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_02 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD0LA_0LE1RA_1LB1LE_0RG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1LD0RA_0RE1LA_1RB1RE_0LG0RC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_03 : ~halts (TM_from_str "1RB0LF_1LC0LA_1LF1LD_1RD0RE_0RB1RE_1RG1LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1RF1RD_1LD0LE_0LB1LE_1LG1RB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_0LA1RG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_0LA1RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA1LE_1RB1LG_0LC0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RA1RE_1LB1RG_0RC0LE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_07 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0RA_1RA0LG_0LC0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0LA_1LA0RG_0RC0LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_08 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LG_0RF0LG_0LC0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RG_0LF0RG_0RC0LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5611_09 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LE0RD_1RC1RD_---1LA_1LG0LA_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_0RE0LD_1LC1LD_---1RA_1RG0RA_0LC1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_10 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RE1LE_1RA0LG_1LC0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RD_0LE1RE_1LA0RG_1RC0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_11 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LD0LB_0RA0LE_1LG0RF_1RD0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_0RD0RB_0LA0RE_1RG0LF_1LD0RB_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5611_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_0RE0LG_0RA1RA_1LD1LE_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---0RD_0LE0RG_0LA1LA_1RD1RE_0RD0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_13 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RC_1LE1RC_1LG0LA_0LB1RB_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LC_1RE1LC_1RG0RA_0RB1LB_0RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_14 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1RB_0LE0LA_1LA0RA_---1LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_0LD1LB_0RE0RA_1RA0LA_---1RG_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_15 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD0LD_0LE0RA_1LA---_1LG1LE_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD0RD_0RE0LA_1RA---_1RG1RE_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_16 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD1LB_1LA1LE_0RA0LD_0LE1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD1RB_1RA1RE_0LA0RD_0RE1RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_17 : ~halts (TM_from_str "1RB0LF_1RC1LD_1LB1RE_1LG1RE_1RF0LD_1LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_1RB1LE_1RG1LE_1LF0RD_1RA0LE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_18 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RA_1LE0RB_1LA1LF_0RG0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1LD1LA_1RE0LB_1RA1RF_0LG0RD_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5611_19 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD1LE_1RF0LC_0LB1LA_0RG---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD1RE_1LF0RC_0RB1RA_0LG---_0LA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5611_20 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1RC_1LE1LB_0LA0LF_0RD0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1LC_1RE1RB_0RA0RF_0LD0RE_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_21 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RF1LD_1LE1LG_1LF0RB_1RA1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_1LF1RD_1RE1RG_1RF0LB_1LA1RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_22 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD1LC_1RE1RA_1RC0RF_---1RD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1RD1RC_1LE1LA_1LC0LF_---1LD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_23 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD1LD_0RE0RA_1RG1RF_0RB---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1RD1RD_0LE0LA_1LG1LF_0LB---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5611_24 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LG1LD_0RB1LF_1RA1RG_---0RC_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1RG1RD_0LB1RF_1LA1LG_---0LC_0LB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
