(* CTL7D_4443.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4443) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RA0LD_1LE---_0LC1LD_1LF0RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LA0RD_1RE---_0RC1RD_1RF0LG_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_01 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD0LA_1LD0RE_0RG1LA_0LE1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1LD0RA_1RD0LE_0LG1RA_0RE1RF_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_02 : ~halts (TM_from_str "1RB0RB_0LC0LG_1LD0LC_1RE---_0RE1RF_1LG0RE_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RG_1RD0RC_1LE---_0LE1LF_1RG0LE_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_03 : ~halts (TM_from_str "1RB0RE_0LC0LB_0RE1LD_1LB1LF_1RA0RA_1LG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RB_0LE1RD_1RB1RF_1LA0LA_1RG---_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_04 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LA1LD_1RA---_0RE0RB_1LD1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1RA1RD_1LA---_0LE0LB_1RD1RG_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4443_05 : ~halts (TM_from_str "1RB0RF_0LC---_1LE1LD_0LC1LG_1RA1RE_1RA1LD_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RE1RD_0RC1RG_1LA1LE_1LA1RD_1RA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_06 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE0LD_1LB---_0RA0RE_1LC0LG_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE0RD_1RB---_0LA0LE_1RC0RG_1RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1RA0LE_0RF0LF_1RD1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RG0RD_1LA0RE_0LF0RF_1LD1RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_08 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE1RC_1LF---_0LG1LF_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE1LC_1RF---_0RG1RF_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RG_1LD0LE_1LF---_0LA1LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_0RD0LG_1RD0RE_1RF---_0RA1RE_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG0LD_1LE---_0RB0LF_0LG1LD_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG0RD_1RE---_0LB0RF_0RG1RD_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_11 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RF_0LE0LA_1RG1LA_0RD1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD1LF_0RE0RA_1LG1RA_0LD1LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_12 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RD_1RG0LE_1RB1LF_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LD_1LG0RE_1LB1RF_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB---_0RA0LE_0LF1LD_1LG0LG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB---_0LA0RE_0RF1RD_1RG0RG_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_14 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LA1RD_1RF0RE_1RD1LA_0LE---_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_0RA1LD_1LF0LE_1LD1RA_0RE---_1RF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_15 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RB0LC_---0LE_0LB0LF_1RA0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_0LB0RC_---0RE_0RB0RF_1LA0RG_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_16 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0LE_1LA1LD_1LF---_1LF0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD0RE_1RA1RD_1RF---_1RF0RG_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_17 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RD_1RG0LA_0LF1LA_1RF1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LD_1LG0RA_0RF1RA_1LF1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_18 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LB1RD_0RE1RC_1LA0LB_1LD1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RB1LD_0LE1LC_1RA0RB_1RD1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_19 : ~halts (TM_from_str "1RB1LF_1LC0LA_1LA0LD_1RE1LG_0RE1RC_1RB0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1RA0RD_1LE1RG_0LE1LC_1LB0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_20 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0RD_0RG0RE_1LF0RB_0LB0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0LD_0LG0LE_1RF0LB_0RB0RA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4443_21 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD0RA_1LE0RF_1LA0LD_1LD---_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1LD0LA_1RE0LF_1RA0RD_1RD---_0LE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_22 : ~halts (TM_from_str "1RB1RA_0RC---_1RD0RG_1LE1RF_0LA1LF_1LE0LE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1LD0LG_1RE1LF_0RA1RF_1RE0RE_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_23 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LG0LD_0RE1RA_0RE1RF_0RC---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RG0RD_0LE1LA_0LE1LF_0LC---_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4443_24 : ~halts (TM_from_str "1RB1RC_1RC0RB_1RD1RA_1LE1LF_0RC0LE_---1LG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LB_1LD1LA_1RE1RF_0LC0RE_---1RG_0LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
