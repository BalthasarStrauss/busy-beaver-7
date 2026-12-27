(* CTL7D_3975.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3975) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_00 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RA1RE_0LA1RF_0RG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LA1LE_0RA1LF_0LG1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_01 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA1LB_1RF0LE_0LG0RF_1RA0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LA1RB_1LF0RE_0RG0LF_1LA0RB_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_02 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RD0RA_1LB1RC_0LF0LB_0LD1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LD0LA_1RB1LC_0RF0RB_0RD1RG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_03 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA1LB_1LA0RE_0LA1RE_0LB0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA1RB_1RA0LE_0RA1LE_0RB0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_04 : ~halts (TM_from_str "1RB1RD_1LC1RB_---0RA_1LE1RG_1LA1LF_0LA1LE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_---0LA_1RE1LG_1RA1RF_0RA1RE_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_05 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD0LC_0LE0LG_1RE0RF_1RA---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD0RC_0RE0RG_1LE0LF_1LA---_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_06 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RE0LD_1RC0LF_0RA1RA_1RD1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LE0RD_1LC0RF_0LA1LA_1LD1RD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_07 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD1RA_1RE0LD_1RF---_1LG0RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RD1LA_1LE0RD_1LF---_1RG0LG_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_08 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD0LC_1LE1RE_1RF1LA_1LC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1LD0RC_1RE1LE_1LF1RA_1RC1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_09 : ~halts (TM_from_str "1RB1RD_1RC0RE_0LA---_0LE1RF_0LF1LE_1RG0LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_0RA---_0RE1LF_0RF1RE_1LG0RA_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_10 : ~halts (TM_from_str "1RB1RD_1RC0RF_0RD0RA_1LE0LF_0LE0LA_1RG0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_0LD0LA_1RE0RF_0RE0RA_1LG0RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_11 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RA_1RE0LD_0LF---_1LA1LF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD1LA_1LE0RD_0RF---_1RA1RF_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_12 : ~halts (TM_from_str "1RB1RE_0LB0RC_1RD0RF_1LA0LD_---1RF_1LD1RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1LD0LF_1RA0RD_---1LF_1RD1LG_0RG1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_13 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_1LE0RC_0RA1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1LD1RC_1RE0LC_0LA1RF_1RA0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_14 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LF0LD_1LA1LG_0RA0RB_0RD1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1RF0RD_1RA1RG_0LA0LB_0LD1RC_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_15 : ~halts (TM_from_str "1RB1RE_0LC1LD_0RD0LB_1RA1LB_1RF0RG_1RA---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_0LD0RB_1LA1RB_1LF0LG_1LA---_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3975_16 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RD1LC_1RA0LB_1RA0RF_---1RG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_1LD1RC_1LA0RB_1LA0LF_---1LG_0LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3975_17 : ~halts (TM_from_str "1RB1RE_0LC1RA_1LD1LC_1RB1LG_1LF0RD_---1LC_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_1RD1RC_1LB1RG_1RF0LD_---1RC_0RE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_18 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RA1LD_1LE0RC_1LF0LD_0LG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_1LA1RD_1RE0LC_1RF0RD_0RG1RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_19 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RA1LD_1LE0RC_1LF0LD_1LG1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_1LA1RD_1RE0LC_1RF0RD_1RG1RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_20 : ~halts (TM_from_str "1RB1RE_0RC0LG_1RD---_1LE1RD_0RA0LF_1LG0LC_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RG_1LD---_1RE1LD_0LA0RF_1RG0RC_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_21 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LF_1LA0RG_1RB1LC_0LE1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1LD0RF_1RA0LG_1LB1RC_0RE1RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_22 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD0RA_1RA0LG_0LF0RG_---1LC_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD0LA_1LA0RG_0RF0LG_---1RC_0RB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_23 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RB_0LE1LD_1LF0RG_1LB0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LB_0RE1RD_1RF0LG_1RB0RF_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3975_24 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1LF_0RA0LC_1RC0RG_0LD0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RD1RF_0LA0RC_1LC0LG_0RD0RB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
