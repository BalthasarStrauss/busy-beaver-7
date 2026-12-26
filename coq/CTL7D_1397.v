(* CTL7D_1397.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1397) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_00 : ~halts (TM_from_str "1RB0RD_1LC---_0LD1LC_0LE1RF_1RE0RD_1LG1RA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD1RC_0RE1LF_1LE0LD_1RG1LA_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1397_01 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LG1LD_1RE0LF_1LD0RA_1LE0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_0RG1RD_1LE0RF_1RD0LA_1RE0RC_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_02 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE---_0RG0RC_0LB0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA0RB_1LE---_0LG0LC_0RB0RA_0LF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_03 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LD1LC_0RE1LD_1RF0LE_1RA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_0RD1RC_0LE1RD_1LF0RE_1LA0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_04 : ~halts (TM_from_str "1RB0RD_1LC0LG_0RA0LD_0LE1RF_1LB0LC_0RC---_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_0LA0RD_0RE1LF_1RB0RC_0LC---_1RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_05 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RA0LC_1RF---_0RG1RC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LA0RC_1LF---_0LG1LC_0LA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_06 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF0RG_0LD0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF0LG_0RD0RC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_07 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF1LD_0RG1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF1RD_0LG1LC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_08 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF1LD_1RG1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF1RD_1LG1LA_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_09 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF0LD_1RG1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF0RD_1LG1RA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_10 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF0LE_1RG1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF0RE_1LG1RA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_11 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF1RG_0LD1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF1LG_0RD1RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_12 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RE0LD_1LE0LG_0LF1RC_1LA0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1LE0RD_1RE0RG_0RF1LC_1RA0LA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_---0LD_1LE1LB_1RB0LA_1RE0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_---0RD_1RE1RB_1LB0RA_1LE0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LF1RA_1RE0LE_0RB1LG_0LD1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RF1LA_1LE0RE_0LB1RG_0RD1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1397_15 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1LC0LD_0RF0RC_1RA0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1LE0RD_1RC0RD_0LF0LC_1LA0LA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_16 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA0LB_1RA0RE_1LF0RF_1RG0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA0RB_1LA0LE_1RF0LF_1LG0RA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_17 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RE1LD_1LC0LB_1RF1RF_0RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LE1RD_1RC0RB_1LF1LF_0LA0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_18 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LD0LD_1RA0LC_0RF1RE_0LB0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1RD0RD_1LA0RC_0LF1LE_0RB0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_19 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LF1LD_0RE0RF_1RC1RA_1RG0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0RF1RD_0LE0LF_1LC1LA_1LG0RB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_20 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD1RA_1RE0RF_0RB1LG_1RE0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD1LA_1LE0LF_0LB1RG_1LE0RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_21 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LA0RD_1RD1LE_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RA0LD_1LD1RE_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_22 : ~halts (TM_from_str "1RB0RD_1RC---_1LC1RA_1RE1RD_1LF1RF_0RG0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RC1LA_1LE1LD_1RF1LF_0LG0RG_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1397_23 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0LA_1RF1LE_0LG1LD_0LC1RA_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD0RA_1LF1RE_0RG1RD_0RC1LA_0RF0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1397_24 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_1LF1RE_1RC1LF_0LG1LE_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LA_1RF1LE_1LC1RF_0RG1RE_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
