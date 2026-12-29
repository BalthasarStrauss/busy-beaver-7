(* CTL7D_6464.v — 19 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6464) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6464_00 : ~halts (TM_from_str "1RB1LG_1LC1LA_0LE0RD_0RB1RD_0LA0LF_0RD0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_0RE0LD_0LB1LD_0RA0RF_0LD0RE_---0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_01 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD0RB_---1LE_1RF0RF_0LD0LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD0LB_---1RE_1LF0LF_0RD0RA_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_02 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RF1LD_0RA1LE_---0LF_1LG0LD_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LF1RD_0LA1RE_---0RF_1RG0RD_0RB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_03 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LF_0RE---_1LF0LA_1RG1LE_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RF_0LE---_1RF0RA_1LG1RE_0LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_04 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LC_1LF0LE_0RG0RC_0LE0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0RC_1RF0RE_0LG0LC_0RE0RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_05 : ~halts (TM_from_str "1RB1RB_1RC1LF_0RD---_1LD1LE_1RG1RA_0RG0RF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RF_0LD---_1RD1RE_1LG1LA_0LG0LF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_06 : ~halts (TM_from_str "1RB1RC_0RC1RE_0RD0RG_1LD1LA_0RC0LF_1LF1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_0LD0LG_1RD1RA_0LC0RF_1RF1LC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6464_07 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD1LF_0RC0LE_0LF0LD_0RA0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD1RF_0LC0RE_0RF0RD_0LA0RG_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_08 : ~halts (TM_from_str "1RB1RD_0RC0RB_1RD1LF_1RE0LF_1LF1RA_---1LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_1LD1RF_1LE0RF_1RF1LA_---1RG_0LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_09 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0LF_1RA---_1LA0LG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0RF_1LA---_1RA0RG_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_10 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0RG1RE_0RG1LF_0LD0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0LG1LE_0LG1RF_0RD0LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6464_11 : ~halts (TM_from_str "1RB1RD_1RC0RE_1RD1RB_1LE0RG_---0LF_1LB0LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1LD1LB_1RE0LG_---0RF_1RB0RA_1LD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_12 : ~halts (TM_from_str "1RB1RE_0LC1RA_0RE1LD_1LC0LD_1RF0RA_1LC1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_0LE1RD_1RC0RD_1LF0LA_1RC1LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_13 : ~halts (TM_from_str "1RB1RE_0LC1RA_0RE1LD_1LC0LD_1RF0RA_1LC1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_0LE1RD_1RC0RD_1LF0LA_1RC1LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_14 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RA0RD_1LE0LB_0LE1RF_1RG---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_1LA0LD_1RE0RB_0RE1LF_1LG---_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_15 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1LA_1LD0LE_1LA1RF_0RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD1RA_1RD0RE_1RA1LF_0LG---_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6464_16 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RD0LB_1RE0RC_1LC0RB_0RA1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RF_1LD0RB_1LE0LC_1RC0LB_0LA1RD_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_17 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LB0RC_0RA1RE_0LC1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_0RB0LC_0LA1LE_0RC1LD_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6464_18 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LF_0LB1LE_0RF0LD_---1RB_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RF_0RB1RE_0LF0RD_---1LB_0RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
