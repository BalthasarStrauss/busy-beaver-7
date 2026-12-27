(* CTL7D_5110.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5110) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_00 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RG_1LE0RC_1RA0LC_1RE0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD1LG_1RE0LC_1LA0RC_1LE0RD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1LC_1RE1RE_0LF0RG_1LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1LD1RC_1LE1LE_0RF0LG_1RC1RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_02 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0RA_0RE0LA_1RC1RF_1LG1RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1RD0LA_0LE0RA_1LC1LF_1RG1LG_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_03 : ~halts (TM_from_str "1RB0LB_1LC0LB_1LD0RA_0RE0LA_1RC1RF_0RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_1RD0LA_0LE0RA_1LC1LF_0LB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_04 : ~halts (TM_from_str "1RB0LB_1LC0LB_1LD0RA_0RE0LB_1RC1RF_0RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_1RD0LA_0LE0RB_1LC1LF_0LB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_05 : ~halts (TM_from_str "1RB0LB_1LC0LB_1LD0RB_0RE0LA_1RC1RF_0RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_1RD0LB_0LE0RA_1LC1LF_0LB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_06 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LE0RB_0RE---_0RF0LB_1RC1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_1RE0LB_0LE---_0LF0RB_1LC1LG_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_07 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LF1LD_1LA1LG_1LG1RF_0RB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RF1RD_1RA1RG_1RG1LF_0LB1LE_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_08 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LG1LD_1RE0LA_1RB0RF_1RE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RG1RD_1LE0RA_1LB0LF_1LE0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_09 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RF0LD_0RA1LD_1RA0RG_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LF0RD_0LA1RD_1LA0LG_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_10 : ~halts (TM_from_str "1RB0LB_1RC0LB_1RD0RG_1LE0LF_---1LA_0RB1LD_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RB_1LD0LG_1RE0RF_---1RA_0LB1RD_1LG1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5110_11 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD---_0RE0LF_1LA0RF_1RA1RG_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD---_0LE0RF_1RA0LF_1LA1LG_0RG0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LA_1RE0RF_1RF0RG_1RB0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RA_1LE0LF_1LF0LG_1LB0RA_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LA_1LB1LG_0RG0RF_---0RA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RA_1RB1RG_0LG0LF_---0LA_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5110_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_0LE0LF_0RA0LE_0LG1LA_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_0RE0RF_0LA0RE_0RG1RA_0LD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5110_15 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1LE1LF_1RF0RA_1LA0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1RE1RF_1LF0LA_1RA0LE_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_16 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LF_0LE0RG_---1LC_0LC1LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1LD1RF_0RE0LG_---1RC_0RC1RF_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_17 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RG_0LF1LE_1RF0RA_1RB0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LG_0RF1RE_1LF0LA_1LB0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_18 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LB_1RF1LC_1RF0RA_---0RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1RB_1LF1RC_1LF0LA_---0LG_1LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5110_19 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD1RE_1RC0LA_0RF1LD_1RD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD1LE_1LC0RA_0LF1RD_1LD1LG_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5110_20 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1LE0RG_1LA1LF_0RA1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LA_1RE0LG_1RA1RF_0LA1RE_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_21 : ~halts (TM_from_str "1RB0LD_1LC0RC_1LE1LD_0RE0RB_1RG0LF_1LA1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_1RE1RD_0LE0LB_1LG0RF_1RA1RF_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_22 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1RB_0RE1LA_1LB1RF_1RG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD1LB_0LE1RA_1RB1LF_1LG1LE_---1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_23 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA0LB_0LF0RE_0RA---_0RG1RF_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RA0RB_0RF0LE_0LA---_0LG1LF_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5110_24 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA1RE_1LB0LE_1RF0LD_0RG---_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA1LE_1RB0RE_1LF0RD_0LG---_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
