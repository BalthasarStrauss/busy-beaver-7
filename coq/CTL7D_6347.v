(* CTL7D_6347.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6347) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_00 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_1LE1RD_0LE0RF_1LC1LA_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_1RE1LD_0RE0LF_1RC1RA_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_01 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RE_1LC1LA_0LD0RD_1LG0RB_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LE_1RC1RA_0RD0LD_1RG0LB_0RG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_02 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0RA_1LD1LE_1RF1RC_0RC0LD_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0LA_1RD1RE_1LF1LC_0LC0RD_0LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_03 : ~halts (TM_from_str "1RB---_1LC0RD_1LG1LA_1LC0RE_0RF1RE_0RG0LG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RG1RA_1RC0LE_0LF1LE_0LG0RG_0RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_04 : ~halts (TM_from_str "1RB---_1LC1RE_1RF1LD_0RE1LE_1RG0LF_0RA0LC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LF1RD_0LE1RE_1LG0RF_0LA0RC_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_05 : ~halts (TM_from_str "1RB---_1RC0LF_1LC1LD_1RB1RE_0RB0RE_1LC0LG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RC1RD_1LB1LE_0LB0LE_1RC0RG_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_06 : ~halts (TM_from_str "1RB---_1RC0RD_1LC0RB_0RE0RC_0RF0LC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RC0LB_0LE0LC_0LF0RC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_07 : ~halts (TM_from_str "1RB---_1RC0RE_1LC1RD_1LG1LE_0RF0RB_0RD1LC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RC1LD_1RG1RE_0LF0LB_0LD1RC_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_0RG1LE_0LD1LF_1LG0RC_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_0LG1RE_0RD1RF_1RG0LC_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6347_09 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RF_0RF0LE_0LD0LC_0RG0RA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LF_0LF0RE_0RD0RC_0LG0LA_1LC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_10 : ~halts (TM_from_str "1RB0LA_0RC1LD_0RD0RC_0RE1LA_1LF0RG_0LF0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_0LD0LC_0LE1RA_1RF0LG_0RF0LG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6347_11 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LE1LD_1LC0RF_1RF1LG_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LB_0RE1RD_1RC0LF_1LF1RG_0LA0RC_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_12 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LE0RD_0RG0RE_1RF0LA_1LA1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1RE0LD_0LG0LE_1LF0RA_1RA1LD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_13 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RD1LC_---1RE_0RG1RF_1LF1LB_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LD1RC_---1LE_0LG1LF_1RF1RB_0LC0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_14 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0RC_1LE0LF_0RB0LF_1LA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD0LC_1RE0RF_0LB0RF_1RA1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_15 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0RB_1LE---_0LE1RA_0LG0RB_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0LD0LB_1RE---_0RE1LA_0RG0LB_1RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_16 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RB_0LG1LB_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0LD1LE_1RF1LB_0RG1RB_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_17 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LG0RD_0RC0RE_0RF0RB_1LD---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RG0LD_0LC0LE_0LF0LB_1RD---_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_18 : ~halts (TM_from_str "1RB0LC_1LC1RG_---1LD_0RE1LG_---0RF_1RA1RF_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_---1RD_0LE1RG_---0LF_1LA1LF_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_19 : ~halts (TM_from_str "1RB0LC_1RC1RB_1RD0LE_1LE1RA_---1LF_0RG1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1LD0RE_1RE1LA_---1RF_0LG1RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_20 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF0RA_1LE0LE_0RB1LA_1RD0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RF0LA_1RE0RE_0LB1RA_1LD0RG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_21 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG1LD_0LE---_0RA1LB_1LG1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RG1RD_0RE---_0LA1RB_1RG1LG_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6347_22 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RC_1LB1LE_0LF0RE_0RC---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LC_1RB1RE_0RF0LE_0LC---_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6347_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LA1LE_0RF1LB_0LA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_0RA1RE_0LF1RB_0RA1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6347_24 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_1LE0LD_0RC0LF_1RA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LA_1RE0RD_0LC0RF_1LA0RB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
