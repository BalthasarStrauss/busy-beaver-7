(* CTL7D_341.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 341) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_00 : ~halts (TM_from_str "1RB0LE_1LC0LB_0LF0LD_1LE---_1LA1LF_1RG0RE_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_0RF0RD_1RE---_1RA1RF_1LG0LE_1LE0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_01 : ~halts (TM_from_str "1RB0LE_1LC0LB_0RD1LA_1LE1RD_0LG0LF_1RC1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_0LD1RA_1RE1LD_0RG0RF_1LC1LB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_02 : ~halts (TM_from_str "1RB0LE_1LC0LB_0RD1LA_1LE1RD_1RG0LF_1RC1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_0LD1RA_1RE1LD_1LG0RF_1LC1LB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_03 : ~halts (TM_from_str "1RB0LE_1LC0LB_0RE0LD_1LB---_0LD0RF_0RA1RG_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_0LE0RD_1RB---_0RD0LF_0LA1LG_0LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_04 : ~halts (TM_from_str "1RB0LE_1LC0LB_1RA0LD_1LB---_0LD0RF_0RG0RA_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_1LA0RD_1RB---_0RD0LF_0LG0LA_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_05 : ~halts (TM_from_str "1RB0LE_1LC0LB_1RC1RD_1RF1LA_0LB0LG_0RB1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_1LC1LD_1LF1RA_0RB0RG_0LB1LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_06 : ~halts (TM_from_str "1RB0LE_1LC0LB_1RC1RD_1RF1LA_1LF0LG_0RB1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_1LC1LD_1LF1RA_1RF0RG_0LB1LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_07 : ~halts (TM_from_str "1RB0LE_1LC0LB_1RD0LB_1RA0RD_1RD1RF_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_1LD0RB_1LA0LD_1LD1LF_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_08 : ~halts (TM_from_str "1RB0LE_1LC0LB_1RF1LD_1LE0LF_1LB1RG_0RA0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_1LF1RD_1RE0RF_1RB1LG_0LA0LE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_09 : ~halts (TM_from_str "1RB0LE_1LC0LB_1RG0RD_---1LE_1LF0LD_0RB1RA_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_1LG0LD_---1RE_1RF0RD_0LB1LA_1LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_10 : ~halts (TM_from_str "1RB0LE_1LC0LC_0LD0LB_1RD1LA_1RG1RF_0RE---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_0RD0RB_1LD1RA_1LG1LF_0LE---_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_11 : ~halts (TM_from_str "1RB0LE_1LC0LD_0LD0LC_0LE0LA_1RF1LA_1RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_0RD0RC_0RE0RA_1LF1RA_1LF1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_12 : ~halts (TM_from_str "1RB0LE_1LC0LD_0RA1LD_1LC0RG_0LF---_1RC0LA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_0LA1RD_1RC0LG_0RF---_1LC0RA_0LD0RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_341_13 : ~halts (TM_from_str "1RB0LE_1LC0LD_1LF1LD_1LA0RE_1RF1LB_0RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1RF1RD_1RA0LE_1LF1RB_0LA0RG_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_14 : ~halts (TM_from_str "1RB0LE_1LC0LD_1LG0LD_0RE---_1RF0LF_0RB1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1RG0RD_0LE---_1LF0RF_0LB1RA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_15 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA0LD_0LE1LB_0LC1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA0RD_0RE1RB_0RC1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_16 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA0LD_0LE1LB_0LC1RF_0RE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA0RD_0RE1RB_0RC1LF_0LE0LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_17 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA0LD_0LE1LB_0LC1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA0RD_0RE1RB_0RC1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_18 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA0LD_0LE1LB_0LC1RF_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA0RD_0RE1RB_0RC1LF_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_19 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_20 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_21 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE0LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_22 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_23 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RG---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LG---_0RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_341_24 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RD1LC_1RE0LB_1RF1RD_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LD1RC_1LE0RB_1LF1LD_0LG---_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
