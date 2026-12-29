(* CTL7D_6340.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6340) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_00 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RF_---0LE_1LA0LB_1RC0RB_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LF_---0RE_1RA0RB_1LC0LB_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_01 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1RF_---0LE_0RB1LF_0LA0LC_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1LF_---0RE_0LB1RF_0RA0RC_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_02 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF0LD_0RE1LC_1LB---_1LG1LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RF0RD_0LE1RC_1RB---_1RG1RD_1RA0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_03 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LA---_0RE0RD_1RF0LF_1LF0LG_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LD_1RA---_0LE0LD_1LF0RF_1RF0RG_0RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_04 : ~halts (TM_from_str "1RB0RA_1LC0LC_1LF1RD_1RE1LE_1LA0LB_0LE0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RC_1RF1LD_1LE1RE_1RA0RB_0RE0RG_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_05 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD---_0RE1LA_1LG0RF_0RD0RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RD---_0LE1RA_1RG0LF_0LD0LB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_06 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LC1RA_0RE---_1LE0RF_0RG0RF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RC1LA_0LE---_1RE0LF_0LG0LF_0LB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6340_07 : ~halts (TM_from_str "1RB0RC_0LC---_1RD1RC_1LE1LG_0RC0LF_0LG0LE_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LD1LC_1RE1RG_0LC0RF_0RG0RE_0LA1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_08 : ~halts (TM_from_str "1RB0RC_1LA0RF_0LD1LC_0LE---_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_0RD1RC_0RE---_0LE1LF_1RG1LB_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_09 : ~halts (TM_from_str "1RB0RC_1RC---_1LC0RD_0RG1RE_1LF1LA_0LF1RA_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RC0LD_0LG1LE_1RF1RA_0RF1LA_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_10 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RG_1RF0RD_0LG0RE_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LG_1LF0LD_0RG0LE_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_11 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE1RD_0RF0RE_0RB0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE1LD_0LF0LE_0LB0RG_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_1LE1LF_1RA1LB_0RF1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_1RE1RF_1LA1RB_0LF1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LA1LD_0LE0LG_0RA1LB_0RD1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RA1RD_0RE0RG_0LA1RB_0LD1LF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_14 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LC1RA_0RE0RF_0RB1LA_1RG0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RC1LA_0LE0LF_0LB1RA_1LG0LD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_15 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RA_0LD1RC_0RF0RE_0RB0LG_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LA_0RD1LC_0LF0LE_0LB0RG_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_16 : ~halts (TM_from_str "1RB0RE_1LB1RC_0RG1RD_1LE1RA_1LA1LF_0RC0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1LC_0LG1LD_1RE1LA_1RA1RF_0LC0RE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_17 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RC_1RE0LG_1LF0RA_0LF0RA_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0LD0LC_1LE0RG_1RF0LA_0RF0LA_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_18 : ~halts (TM_from_str "1RB0RF_0LB1LC_0LD0LE_0RA1LF_0RD---_0LG1RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1RC_0RD0RE_0LA1RF_0LD---_0RG1LA_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_19 : ~halts (TM_from_str "1RB0RF_0RC0LA_0RD1LA_1LE---_0LE1RA_1LF0RG_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_0LD1RA_1RE---_0RE1LA_1RF0LG_0LC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6340_20 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RC_1LE1LF_0RA1LB_0RG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LC_1RE1RF_0LA1RB_0LG1LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_21 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LA---_0RG1LE_1RA0LB_0RD1RA_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_1RA---_0LG1RE_1LA0RB_0LD1LA_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_22 : ~halts (TM_from_str "1RB0RF_0RC1RC_1LD0RB_0LD1LE_1LF---_0LA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LC_1RD0LB_0RD1RE_1RF---_0RA1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_23 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD0RF_1LE1RA_1LB1LF_1RG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RD0LF_1RE1LA_1RB1RF_1LG0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6340_24 : ~halts (TM_from_str "1RB0RF_1LC1RF_---0LD_1LE0LG_1LA0LB_1LD0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_---0RD_1RE0RG_1RA0RB_1RD0LA_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
