(* CTL7D_6111.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6111) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_00 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RF_1LB0LE_0RF0LD_1RC1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LF_1RB0RE_0LF0RD_1LC1RA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_01 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_0LD0LF_0RE1LG_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LC_0RA1RE_0RD0RF_0LE1RG_0RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_02 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LB0LE_0LA1LF_1LG1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1RB0RE_0RA1RF_1RG1RB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_03 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD1RF_1LA1LB_0LA0LG_1LE1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1RD1LF_1RA1RB_0RA0RG_1RE1LC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_04 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LD0LB_1LG1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_1RD0RB_1RG1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_05 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD0LC_1LE1LG_1LF1LC_0RD---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD0RC_1RE1RG_1RF1RC_0LD---_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_06 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1LF_1LE0RG_1RA0LC_1LC1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1RF_1RE0LG_1LA0RC_1RC1RE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_07 : ~halts (TM_from_str "1RB0RB_0RC1RC_1LD1RB_0LE---_0RA0LF_1LE1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LC_1RD1LB_0RE---_0LA0RF_1RE1RG_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_08 : ~halts (TM_from_str "1RB0RB_1LC0RB_1LE0LD_0RA0RD_0LC0LF_0LG---_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LB_1RE0RD_0LA0LD_0RC0RF_0RG---_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_09 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LC1RA_1LD0RE_1LE0RF_1RG0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RC1LA_1RD0LE_1RE0LF_1LG0LB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_10 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LA_1LE0LD_0RF1LD_1RG0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RA_1RE0RD_0LF1RD_1LG0LF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_11 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RA1LD_0LC1LE_0LF0RC_1RC1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0LA1RD_0RC1RE_0RF0LC_1LC1RG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_12 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RA1LD_0LC0LF_1LC0RA_0LG---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0LA1RD_0RC0RF_1RC0LA_0RG---_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LE0LD_1RC---_1LF1LA_1LB0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RE0RD_1LC---_1RF1RA_1RB0LG_0LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD1RC_0RC1LE_0LG0LF_1LA0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD1LC_0LC1RE_0RG0RF_1RA0RA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_15 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0LG_0LA0LE_1LC0LF_1LG---_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD0RG_0RA0RE_1RC0RF_1RG---_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_16 : ~halts (TM_from_str "1RB0RB_1RC0RE_0LC1LD_1RE1RD_0RF0RG_1LC---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_0RC1RD_1LE1LD_0LF0LG_1RC---_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_17 : ~halts (TM_from_str "1RB0RC_0LA1LG_1LD---_1LE0LB_0RF1LD_0RG1RF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1RG_1RD---_1RE0RB_0LF1RD_0LG1LF_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_18 : ~halts (TM_from_str "1RB0RC_0RC0RA_1RD0RD_1LE1LB_0LD1LF_0LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_1LD0LD_1RE1RB_0RD1RF_0RG---_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_19 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RA1LD_1RE0LB_---0RF_1LB1RA_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_0LA1RD_1LE0RB_---0LF_1RB1LA_0LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_20 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RF0LD_1LE0LE_0RA1RB_---1RG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LF0RD_1RE0RE_0LA1LB_---1LG_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6111_21 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LE0LD_0RB1RB_0RD1LF_1LG1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0RE0RD_0LB1LB_0LD1RF_1RG1RA_---1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6111_22 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LE0LD_0RB1RB_0RF1LG_0RD---_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0RE0RD_0LB1LB_0LF1RG_0LD---_1RE1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_23 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LD1RD_1LF0RE_0RD0LB_1LB1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0RD1LD_1RF0LE_0LD0RB_1RB1RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6111_24 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LG_1RE0LF_1LF1RC_0RA0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0LD1RG_1LE0RF_1RF1LC_0LA0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
