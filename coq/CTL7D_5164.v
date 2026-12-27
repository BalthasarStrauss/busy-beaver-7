(* CTL7D_5164.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5164) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_00 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RD0LB_0RE1LA_1RB0RC_1RG1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LD0RB_0LE1RA_1LB0LC_1LG1RG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_01 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1RA_0RE1LA_1LB1RF_1RG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD1LA_0LE1RA_1RB1LF_1LG1LE_---1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_02 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA0LB_1RF0RE_0RA---_0LF0LG_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RA0RB_1LF0LE_0LA---_0RF0RG_1RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_03 : ~halts (TM_from_str "1RB0LD_1RC0LE_0LA0RF_1RG1LE_1LB0LB_0RC0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_0RA0LF_1LG1RE_1RB0RB_0LC0LD_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RF_1LB0LE_1LA1RD_1RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LF_1RB0RE_1RA1LD_1LC0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_05 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LD0RG_1RA0LE_1LA1LF_0LE0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RD0LG_1LA0RE_1RA1RF_0RE0RF_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LC_0LC1RD_1RF1RB_1LB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RC_0RC1LD_1LF1LB_1RB1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0LF_1LC0LE_1LA0LD_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0RF_1RC0RE_1RA0RD_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RE_1RB1LC_1RA1LE_---0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LE_1LB1RC_1LA1RE_---0LG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_09 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_1RA1LA_1RF0LE_1RC0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LG_1LA1RA_1LF0RE_1LC0LE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5164_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD---_1RE1LD_1RF0LA_0RG0RF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD---_1LE1RD_1LF0RA_0LG0LF_1RA1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RA_0RG0LC_0RF0RC_1LG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LA_0LG0RC_0LF0LC_1RG0LD_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_12 : ~halts (TM_from_str "1RB0LE_0LC---_1RE0RD_1RC0LD_1LF1RB_0LD1LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LE0LD_1LC0RD_1RF1LB_0RD1RG_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_13 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RD0LC_1RE0RC_1LB0RG_1RC0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RF_1LD0RC_1LE0LC_1RB0LG_1LC0LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_14 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RG_1LA1RA_1LF0LA_0LA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LG_1RA1LA_1RF0RA_0RA0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_15 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0LA_1LA1RB_1LC0LF_1RE1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0RA_1RA1LB_1RC0RF_1LE1RC_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5164_16 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RA1LD_0RA0LD_1LF---_1RB0LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LA1RD_0LA0RD_1RF---_1LB0RG_0RC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_17 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE1LD_1LC0LC_0RA0LE_---1RG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RE1RD_1RC0RC_0LA0RE_---1LG_0LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_18 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LG_---1LA_1RC0LC_1RB1RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1RG_---1RA_1LC0RC_1LB1LE_0RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_19 : ~halts (TM_from_str "1RB0LE_1RC1LC_1RD0RE_1LA1RG_1RG0LF_0LE1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1LD0LE_1RA1LG_1LG0RF_0RE1RA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_20 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD0RG_1RE0RA_1LF1LF_0RG1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD0LG_1LE0LA_1RF1RF_0LG1RA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_21 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD0LE_1RE0RF_1LC1LE_0RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1LD0RE_1LE0LF_1RC1RE_0LA1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_22 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RG_1LD1RA_1RF0LA_0LD1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_0LD0LG_1RD1LA_1LF0RA_0RD1RA_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5164_23 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LD0RE_1LE0LG_1RC1RB_0RC1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1RD0LE_1RE0RG_1LC1LB_0LC1RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5164_24 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0LE_1RE1RB_1LA1RA_1LB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0RE_1LE1LB_1RA1LA_1RB1RG_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
