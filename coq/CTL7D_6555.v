(* CTL7D_6555.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6555) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_00 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD0RA_0LF1LE_1LD0LD_1RA1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0RD0LA_0RF1RE_1RD0RD_1LA1RB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_01 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD1RC_1LE0LE_0LA0LF_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LC_1LD1LC_1RE0RE_0RA0RF_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6555_02 : ~halts (TM_from_str "1RB0RG_0LC---_1LE0RD_1RC1RE_1RA0LF_1LE1LF_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RE0LD_1LC1LE_1LA0RF_1RE1RF_0LD0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_03 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RE0LD_1LC1LD_1LF1RE_---0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1LE0RD_1RC1RD_1RF1LE_---0LG_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_04 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0RF_1LE0LB_0LA1LF_0LE1LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0LF_1RE0RB_0RA1RF_0RE1RF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_05 : ~halts (TM_from_str "1RB0RG_1LC---_1RF1LD_0LE1LG_0RC1LE_1LD1RF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LF1RD_0RE1RG_0LC1RE_1RD1LF_1RC1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_06 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE1LD_1LB1RF_---1RB_0RA0RE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LE1RD_1RB1LF_---1LB_0LA0LE_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_07 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RA0RD_---0LE_1LF1RC_0LB0LE_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0LA0LD_---0RE_1RF1LC_0RB0RE_1LE0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_08 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0RG_0LE0LE_1LF1LC_1LA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0LG_0RE0RE_1RF1RC_1RA0RC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_09 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE1LD_0LC0LB_1LF0RA_---0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE1RD_0RC0RB_1RF0LA_---0RG_1RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6555_10 : ~halts (TM_from_str "1RB1LB_0LC1LD_0RA1LC_1LE1RD_1RG1RF_1RB0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_0LA1RC_1RE1LD_1LG1LF_1LB0LE_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6555_11 : ~halts (TM_from_str "1RB1LB_1RC1LD_1RD1RF_1LB1RE_---0LB_0RF0RG_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1LD1LF_1RB1LE_---0RB_0LF0LG_1LG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RA0LC_---1RE_0RF1RA_1RG1LF_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1LA0RC_---1LE_0LF1LA_1LG1RF_1LC0LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6555_13 : ~halts (TM_from_str "1RB1LC_1LC---_0RG1LD_0LE1LC_0RF0LC_0RA1RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0LG1RD_0RE1RC_0LF0RC_0LA1LG_1RE1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_14 : ~halts (TM_from_str "1RB1LC_1LC0LC_1LD1LB_1RE1RF_1RB0RF_---0RG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1RD1RB_1LE1LF_1LB0LF_---0LG_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_15 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RD1LB_1RB0RE_1RC0RA_0LG1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1LD1RB_1LB0LE_1LC0LA_0RG1RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_16 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD0LE_1LC1RF_0LD0LE_0RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RD_1LD0RE_1RC1LF_0RD0RE_0LG0LB_0LA---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_17 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD0LC_1RE---_0LF0RA_1RC1LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1LD0RC_1LE---_0RF0LA_1LC1RG_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6555_18 : ~halts (TM_from_str "1RB1LD_1LC0LB_1RA0LB_---0RE_0RG1RF_1RE0LA_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_1LA0RB_---0LE_0LG1LF_1LE0RA_1LC0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6555_19 : ~halts (TM_from_str "1RB1LD_1LC0LC_0RD0LB_1RD1RE_0RF---_1RG0RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_0LD0RB_1LD1LE_0LF---_1LG0LF_0LA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_20 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RE_0LA0LE_0LF0RG_0RG1LC_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LE_0RA0RE_0RF0LG_0LG1RC_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_21 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_1LF0RB_1RD0LA_---0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_1RF0LB_1LD0RA_---0RG_1RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_22 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD0LB_1RE0LC_1LF1RB_0LC0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD0RB_1LE0RC_1RF1LB_0RC0LA_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_23 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LC1RB_0RF0LA_1LB0LE_1LE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RC1LB_0LF0RA_1RB0RE_1RE0LG_1LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6555_24 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE1RD_0RG0LA_1LC0LB_1RC---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LE1LD_0LG0RA_1RC0RB_1LC---_1RB0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
