(* CTL7D_3111.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3111) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_00 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE0RF_1RA0LA_1RG1RA_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE0LF_1LA0RA_1LG1LA_0RF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_01 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_1RA0RD_1LF1LC_1LG0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_1LA0LD_1RF1RC_1RG0RA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_02 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RD1LC_1LB0RC_1RB1LF_1LG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_1LD1RC_1RB0LC_1LB1RF_1RG0RA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_03 : ~halts (TM_from_str "1RB0LE_0LC1RB_1LF0RD_1RE---_0RC1LB_1LG0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LB_1RF0LD_1LE---_0LC1RB_1RG0RG_0RA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3111_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RG_0LA0RA_1RF1LE_0RD0LA_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LG_0RA0LA_1LF1RE_0LD0RA_0RG1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3111_05 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LB1RC_1LA1RB_0LB1LF_1LG1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RB1LC_1RA1LB_0RB1RF_1RG1RB_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD1RA_1LE0RG_1LA0LF_1LE1RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD1LA_1RE0LG_1RA0RF_1RE1LC_1RF---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_07 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LD_1LA0RB_1LC1LF_0LA1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RD_1RA0LB_1RC1RF_0RA1RG_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_08 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0RG_1RE0LB_1LA0LF_0LD1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0LG_1LE0RB_1RA0RF_0RD1LE_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_09 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1LA_1LC1LC_1LA0LF_1LG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1RA_1RC1RC_1RA0RF_1RG---_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_10 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LA_1LE1LB_1LF0LC_1LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_0LD1RA_1RE1RB_1RF0RC_1RA0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_11 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_1RB0LG_1LF1RA_0LG---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LF_1LB0RG_1RF1LA_0RG---_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_12 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RA_1RE1RF_0LA1LA_1RG---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0LA_1LE1LF_0RA1RA_1LG---_1RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_13 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_14 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD---_1RE0RD_0LB0LA_1RF1LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD---_1LE0LD_0RB0RA_1LF1RG_1LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_15 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RB_1LA1RF_1LD1LE_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LB_1RA1LF_1RD1RE_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_16 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RD_1RC1RG_0RA1LF_0LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LD_1LC1LG_0LA1RF_0RA0RF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_17 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LE0RB_1LF1LD_0RF0LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD---_1RE0LB_1RF1RD_0LF0RG_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_18 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RG1RD_1LE0LF_0LA1LD_0LA1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LG1LD_1RE0RF_0RA1RD_0RA1LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_19 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RA0RD_1RE0RG_1LF1LF_0LA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0LA0LD_1LE0LG_1RF1RF_0RA0RF_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_20 : ~halts (TM_from_str "1RB0LE_1LC---_1LD1RD_0LE0RE_1RF0LF_0RG1LA_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD1LD_0RE0LE_1LF0RF_0LG1RA_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_21 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_1RB1LD_1LG0LF_---0LG_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_1LB1RD_1RG0RF_---0RG_1LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3111_22 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LD1LC_1RA1LF_---1LA_0LG0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RD1RC_1LA1RF_---1RA_0RG0LC_1LA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_23 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD0LB_0RA---_1RF0LE_0RA1RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD0RB_0LA---_1LF0RE_0LA1LA_1RB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3111_24 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RD0LB_0RE0RC_1LF0RG_0LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_1LD0RB_0LE0LC_1RF0LG_0RA0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
