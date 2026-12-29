(* CTL7D_6685.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6685) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6685_00 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RG0LD_1LE1LC_0RA0LB_1RE---_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LG0RD_1RE1RC_0LA0RB_1LE---_1LF0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_01 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RA0RB_1LE1RG_0LB0LD_1RD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LA0LB_1RE1LG_0RB0RD_1LD0RD_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_02 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RA0RB_1LE1RG_0LB0LD_1RD1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LA0LB_1RE1LG_0RB0RD_1LD1LB_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_03 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RA0LD_1RE---_1LF1RC_0LG0LE_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LA0RD_1LE---_1RF1LC_0RG0RE_0LD0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_04 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RA0RD_0LB0LE_1LD1RC_1RE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LA0LD_0RB0RE_1RD1LC_1LE1LG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_05 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD0RD_1LE1RA_1LB0LB_1RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1LD0LD_1RE1LA_1RB0RB_1LG1LB_---1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_1RD1RA_0LE0RG_1LB0RF_1LD1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1LD1LA_0RE0LG_1RB0LF_1RD1LB_1LE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_07 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0RF_1LE0LB_0LA1LF_0LE1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0LF_1RE0RB_0RA1RF_0RE1RF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_08 : ~halts (TM_from_str "1RB0RG_0RC0RE_0LD1LF_1LE0LB_0RF0LD_1LC1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_0RD1RF_1RE0RB_0LF0RD_1RC1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_09 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RD_0LE0RF_1RA0LD_0LB---_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD1LD_0RE0LF_1LA0RD_0RB---_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_10 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RD0RB_1LE1RF_0LB0LD_0RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LD0LB_1RE1LF_0RB0RD_0LA0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_11 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RA0LD_1RE---_1LF1RC_0LB0LE_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0LA0RD_1LE---_1RF1LC_0RB0RE_1LE0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_12 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0LF_1RF0LE_1LD0LB_1LD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RB0RF_1LF0RE_1RD0RB_1RD0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_13 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1LA_1RE0RB_1RF---_1LG0LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD1RA_1LE0LB_1LF---_1RG0RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_14 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0LE_0RA1LC_1RE1LF_0LD0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RB0RE_0LA1RC_1LE1RF_0RD0RC_0LB---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_15 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD1RF_0LA1LE_1RG1LD_1RB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RD1LF_0RA1RE_1LG1RD_1LB1LF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6685_16 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RC_1LE1RD_1RF0LA_1RG1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LC_1RE1LD_1LF0RA_1LG1LF_0RB---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_17 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RE1RD_0RF0LA_0LA1RC_1LG0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0LE1LD_0LF0RA_0RA1LC_1RG0LG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_18 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RE1RD_0RF0LA_1LE1RC_1LB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0LE1LD_0LF0RA_1RE1LC_1RB0LG_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_19 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0RA_1LA1LG_---0RF_1LG1RA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD0LA_1RA1RG_---0LF_1RG1LA_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6685_20 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_0RE1RF_1LB0RD_1RG1RF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RA_0LE1LF_1RB0LD_1LG1LF_1LA0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_21 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LC_1RE1RG_1LD0LB_1RD---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RD0RC_1LE1LG_1RD0RB_1LD---_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_22 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD0RA_1LG1LE_0LF1RE_1LA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_0RD0LA_1RG1RE_0RF1LE_1RA0RB_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_23 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD0RG_1LE0LD_1RF1RB_1LE0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RD0LG_1RE0RD_1LF1LB_1RE0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6685_24 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RB_1LA---_1LF0LC_1RE0LG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0RD1LB_1RA---_1RF0RC_1LE0RG_1LF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
