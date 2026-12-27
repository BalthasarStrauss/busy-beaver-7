(* CTL7D_5111.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5111) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_00 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD0LA_1LE0RG_0LF0RD_1LC0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_0LD0RA_1RE0LG_0RF0LD_1RC0RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_01 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RF_1RG0LE_1LB1LE_0RB0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RD_1RA0LF_1LG0RE_1RB1RE_0LB0LD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RA_0LC0LE_0LB1LF_---0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LA_0RC0RE_0RB1RF_---0RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LF_1RF1LC_0RA0LC_1RB0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RF_1LF1RC_0LA0RC_1LB0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LA_1LC1RC_---1RF_0RG1RB_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RA_1RC1LC_---1LF_0LG1LB_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD0RG_1LE1LD_1LA0LE_1RB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_0RD0LG_1RE1RD_1RA0RE_1LB1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_0LF0LE_0LB0LF_1LA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LA_0RF0RE_0RB0RF_1RA0LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_0LF0LE_0LB0RD_1LA1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LA_0RF0RE_0RB0LD_1RA1LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_0LF0LE_0LB1LA_1LG1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LA_0RF0RE_0RB1RA_1RG1LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1RF1LE_0LF0LE_1RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LF_1LF1RE_0RF0RE_1LA1RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5111_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_0LC1LC_0RA0LD_1LB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1LF_0RC1RC_0LA0RD_1RB0LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_11 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LC0RD_1LE1RB_1LF1RD_1LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_1RC0LD_1RE1LB_1RF1LD_1RA1RF_---1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5111_12 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD0LA_0LE---_1LG0RF_1RE0RC_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD0RA_0RE---_1RG0LF_1LE0LC_0RA0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_13 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RG_1LB0RG_1RB1LF_0LB0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD1LG_1RB0LG_1LB1RF_0RB0RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_14 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RA_1LE0RG_1LA1LF_0LB---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LA_1RE0LG_1RA1RF_0RB---_0RD0RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_15 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0RG_1LE1LE_1LF1LE_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0LG_1RE1RE_1RF1RE_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_16 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD0RF_0RA0RG_1LA0LC_1LE---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD0LF_0LA0LG_1RA0RC_1RE---_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_17 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0LA_1LE1RA_0LB0LF_1LD1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0RA_1RE1LA_0RB0RF_1RD1RC_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_18 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RD1LA_0LB1RE_1LF0RD_---1LG_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LD1RA_0RB1LE_1RF0LD_---1RG_1LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_19 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RF0LD_0LE1LB_1RC1LF_0LG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_0LF0RD_0RE1RB_1LC1RF_0RG0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_20 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RF_0LD0LF_0LC0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LF_0RD0RF_0RC0LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5111_21 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LA---_0LF1LC_0RA1LG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LB0RD_1RA---_0RF1RC_0LA1RG_0LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_22 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RF1LD_0RA0LA_0LC---_0LF0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LF1RD_0LA0RA_0RC---_0RF0LG_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_23 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RE_1LA0RF_1RG0LF_0LE1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LE_1RA0LF_1LG0RF_0RE1RA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5111_24 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RE_1LA1RG_1RG0LF_0RD1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LE_1RA1LG_1LG0RF_0LD1RA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
