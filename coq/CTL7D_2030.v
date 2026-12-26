(* CTL7D_2030.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2030) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_00 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RA0LD_1LA0LB_---0LF_0LB0RF_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LA0RD_1RA0RB_---0RF_0RB0LF_0LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_01 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RA0LD_1LA0LB_---0LF_0LB1LC_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LA0RD_1RA0RB_---0RF_0RB1RC_0LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_02 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RA0LD_1LE1RF_1RD1LB_0RC0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LA0RD_1RE1LF_1LD1RB_0LC0LD_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_03 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RE0LD_1LC0LB_0LE0RF_1RA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LE0RD_1RC0RB_0RE0LF_1LA0LE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_04 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RE0LD_1LC0LB_0LE0RF_1RA1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LE0RD_1RC0RB_0RE0LF_1LA1RC_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_05 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RE1LD_0LB---_1LB1RF_0RA1RC_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LE1RD_0RB---_1RB1LF_0LA1LC_0RC0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_06 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF0LD_1RA0LC_1RA0RE_0LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LF0RD_1LA0RC_1LA0LE_0RG0LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_07 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF0LD_1RA1LD_0RA1LB_---0RA_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LF0RD_1LA1RD_0LA1RB_---0LA_0LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_08 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF0LD_1RE0LC_1LD---_0LA0LC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LF0RD_1LE0RC_1RD---_0RA0RC_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_09 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF0LD_1RE0LC_1LF---_0RA0LC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LF0RD_1LE0RC_1RF---_0LA0RC_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_10 : ~halts (TM_from_str "1RB1RG_1LC0LF_0LD0LC_1RE0RB_1RD0RF_1RB1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0RD0RC_1LE0LB_1LD0LF_1LB1LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_11 : ~halts (TM_from_str "1RB1RG_1LC0LF_0LE0LD_1LE0LC_1RF0RD_1RA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0RE0RD_1RE0RC_1LF0LD_1LA0LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2030_12 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RC1LD_1RE1LB_---0RF_0LD1RA_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LC1RD_1LE1RB_---0LF_0RD1LA_1LB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2030_13 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RC1LD_1RE1LB_---0RF_0LD1RA_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LC1RD_1LE1RB_---0LF_0RD1LA_1LF1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_14 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RD0LB_1RF1LE_1RE0RC_1LB0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LD0RB_1LF1RE_1LE0LC_1RB0LA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_15 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RE0LD_0LC0LB_0RA1RE_0RG0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LE0RD_0RC0RB_0LA1LE_0LG0RF_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_16 : ~halts (TM_from_str "1RB1RG_1LC0LF_1LD0LB_0LE0LC_1RA---_1LB0RE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1RD0RB_0RE0RC_1LA---_1RB0LE_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_17 : ~halts (TM_from_str "1RB1RG_1LC0LF_1LD0LB_0RE0LC_1RF0LE_0RD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1RD0RB_0LE0RC_1LF0RE_0LD0LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_18 : ~halts (TM_from_str "1RB1RG_1LC0LF_1LE0LD_0LC0LB_0RF---_1RE1RA_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1RE0RD_0RC0RB_0LF---_1LE1LA_0LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_19 : ~halts (TM_from_str "1RB1RG_1LC0LF_1LE0LD_0LC0LB_0RF---_1RE1RA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1RE0RD_0RC0RB_0LF---_1LE1LA_0LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_20 : ~halts (TM_from_str "1RB1RG_1LC0LF_1LF0LD_0LE0LC_1LF1LD_0RA1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1RF0RD_0RE0RC_1RF1RD_0LA1LF_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2030_21 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RA1LD_1RE1LB_---0RF_0LD1RA_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LA1RD_1LE1RB_---0LF_0RD1LA_1LB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_22 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RD0LD_1LB1RE_1RC1RF_0RA1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LD0RD_1RB1LE_1LC1LF_0LA1RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_23 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RD0LD_1LE1RE_1RC1RF_0RA1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LD0RD_1RE1LE_1LC1LF_0LA1RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2030_24 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_0LB1LC_---0RA_1RA0RC_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_0RB1RC_---0LA_1LA0LC_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
