(* CTL7D_3230.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3230) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3230_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RD0LC_1LE0LF_1RA0LD_1LD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1LD0RC_1RE0RF_1LA0RD_1RD0LG_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD1LD_1RA0LF_0RD1RF_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RD1RD_1LA0RF_0LD1LF_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_---0LD_1LE1LG_1RB1LA_1RE0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_---0RD_1RE1RG_1LB1RA_1LE0RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_03 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RA0LD_1LB1LD_---0LF_1RF0RC_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0LA0RD_1RB1RD_---0RF_1LF0LC_0RC1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_04 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_1LC0LF_1RA1LE_1LG1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_1RC0RF_1LA1RE_1RG1RC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_05 : ~halts (TM_from_str "1RB0RE_1LC1LF_0LD0LB_0RD1LE_1RA0LF_1LG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0RD0RB_0LD1RE_1LA0RF_1RG1LD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1RD1LB_1RF1RG_1LC---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1LD1RB_1LF1LG_1RC---_0LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE1LD_1LC0LC_0RF0LG_1RB---_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE1RD_1RC0RC_0LF0RG_1LB---_0LF1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA1LF_1RA1RG_0LE0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LA1RF_1LA1LG_0RE0RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_09 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LB_0RA1LF_1LF1RG_0LC0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RD0RB_0LA1RF_1RF1LG_0RC0LD_0LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LD_1RG0RF_1RA1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RD_1LG0LF_1LA1RA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1LE0LC_1RA1LE_0RE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_1RE0RC_1LA1RE_0LE1LG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_1RA0LB_1RF1LG_---1LG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RC_1LA0RB_1LF1RG_---1RG_0LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_13 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD0LD_0LE1LC_1RA0LF_0LA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1RD0RD_0RE1RC_1LA0RF_0RA1RG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3230_14 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0RG_1LE0RD_1RA0LF_1LB1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD0LG_1RE0LD_1LA0RF_1RB1LG_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_15 : ~halts (TM_from_str "1RB0RE_1RC1LB_0LD1RA_0RG0LB_0RD0RF_0RC1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_0RD1LA_0LG0RB_0LD0LF_0LC1LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_16 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD1RE_---0RA_1RF0LG_0LB1LF_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD1LE_---0LA_1LF0RG_0RB1RF_1LG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_17 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD1RB_1LE0LD_1RA0LC_0RA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD1LB_1RE0RD_1LA0RC_0LA0RG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_18 : ~halts (TM_from_str "1RB0RF_0LC---_0LD1LC_1RE0LE_1RF1LA_1LC0LG_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_0RD1RC_1LE0RE_1LF1RA_1RC0RG_0LF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_19 : ~halts (TM_from_str "1RB0RF_0LC---_1RF0LD_1LE1LD_1LC1RE_1RA0RG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LF0RD_1RE1RD_1RC1LE_1LA0LG_1LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_20 : ~halts (TM_from_str "1RB0RF_0LC0RA_---1LD_1LE0LB_1RF0LD_0RG0RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_---1RD_1RE0RB_1LF0RD_0LG0LA_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_21 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD1LC_0RE0LG_---1LF_1RG1LB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RD1RC_0LE0RG_---1RF_1LG1RB_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_22 : ~halts (TM_from_str "1RB0RF_0LC1RF_---1RD_0LE0RG_1LA1LE_1LG1LD_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_---1LD_0RE0LG_1RA1RE_1RG1RD_0LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_23 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1LD_1LE0LF_1RA0LC_0RE1RG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0RD1RD_1RE0RF_1LA0RC_0LE1LG_1RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3230_24 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_1RE1LA_1LF0LA_0LB1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_1LE1RA_1RF0RA_0RB1RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
