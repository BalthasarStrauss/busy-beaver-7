(* CTL7D_3251.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3251) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_00 : ~halts (TM_from_str "1RB1RF_1RC0LG_0RD1LF_1RE---_0RF0RA_1LB1RF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_0LD1RF_1LE---_0LF0LA_1RB1LF_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_01 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD---_1LF1LE_0LD0RF_1LG0LB_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD---_1RF1RE_0RD0LF_1RG0RB_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_02 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LA_1RC1LE_0LF0LD_1RB0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RA_1LC1RE_0RF0RD_1LB0RG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_0LC0RD_1LA1LE_0RE0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_0RC0LD_1RA1RE_0LE0LG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_04 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD0RC_1RE0RA_1LF0LE_1RD0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1LD0LC_1LE0LA_1RF0RE_1LD0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_05 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD1RF_1LE0RB_1LF1LG_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD1LF_1RE0LB_1RF1RG_1LA0RF_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_06 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LD1RF_0LE0LD_1RE1LC_---0RA_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1RD1LF_0RE0RD_1LE1RC_---0LA_0LC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_07 : ~halts (TM_from_str "1RB1RG_0LC---_1LE1LD_1LC0RF_1LF1RE_0RG0LA_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RE1RD_1RC0LF_1RF1LE_0LG0RA_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_08 : ~halts (TM_from_str "1RB1RG_0LC---_1RA1RD_1LE0RC_1LF0LD_0RA0LG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1LA1LD_1RE0LC_1RF0RD_0LA0RG_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_09 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RA1RD_1RE1LB_0RF1RA_1LG0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LA1LD_1LE1RB_0LF1LA_1RG0LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_10 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA1LB_1RE1RF_---0LF_0LA1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RA1RB_1LE1LF_---0RF_0RA1LA_1RC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_11 : ~halts (TM_from_str "1RB1RG_0RC0LC_1RD1RA_1LE1LD_1LF0LE_---0LA_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_1LD1LA_1RE1RD_1RF0RE_---0RA_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0LF_1LE1LA_---0LF_1LG0LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0RF_1RE1RA_---0RF_1RG0RG_1LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_13 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0RC_0LE0LD_1RA0LF_0RD1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD0LC_0RE0RD_1LA0RF_0LD1RE_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3251_14 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LC1LD_0LE---_0LF0LE_1RF0RA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RC1RD_0RE---_0RF0RE_1LF0LA_1LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3251_15 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RA_0LE0LD_1RB1LD_1LD1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0LA_0RE0RD_1LB1RD_1RD1LB_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_16 : ~halts (TM_from_str "1RB1RG_1LC---_1RF0RD_1RC0LE_1LD1LF_1LG0RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LF0LD_1LC0RE_1RD1RF_1RG0LG_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LG0LD_1LE0LE_0RB0RF_---0LB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RG0RD_1RE0RE_0LB0LF_---0RB_1LB0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_18 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LB0LC_0RE1RF_1RF1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RB0RC_0LE1LF_1LF1LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_19 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0RD_1RA1LB_0LF0RA_0RD1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_0RE0LD_1LA1RB_0RF0LA_0LD1RC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_20 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LD_1RA0LC_1RF1RF_1RA1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RD_1LA0RC_1LF1LF_1LA1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_21 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RD1LB_---0RE_1RF1RD_1RA0LB_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_1LD1RB_---0LE_1LF1LD_1LA0RB_1LD0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_22 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD0LC_0LB1LE_0RF1RF_1RA1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD0RC_0RB1RE_0LF1LF_1LA1LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_23 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD0LC_0LB1RE_0RF1RF_1RA1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD0RC_0RB1LE_0LF1LF_1LA1LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3251_24 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LA1RD_0RB1LE_---0LF_1RD0LD_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0RA1LD_0LB1RE_---0RF_1LD0RD_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
