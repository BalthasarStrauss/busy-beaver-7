(* CTL7D_1585.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1585) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_00 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LF0LD_1LA1LG_0RA0RB_0RD1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1RF0RD_1RA1RG_0LA0LB_0LD1RC_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_01 : ~halts (TM_from_str "1RB1RE_0LC0RC_0LE0RD_1LB---_1RF0LG_0RG0RF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_0RE0LD_1RB---_1LF0RG_0LG0LF_1LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_02 : ~halts (TM_from_str "1RB1RE_0LC0RC_1LE1RD_1LE---_0RG0LF_1LB0LA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1RE1LD_1RE---_0LG0RF_1RB0RA_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_03 : ~halts (TM_from_str "1RB1RE_0LC0RC_1LG1RD_1LE---_0RG0LF_1LB0LA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1RG1LD_1RE---_0LG0RF_1RB0RA_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_04 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RA0LD_1RC1LC_0LF1RG_1LB0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1LA0RD_1LC1RC_0RF1LG_1RB0LF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_05 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RE1RD_1LE---_0RG0LF_1LB0LA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1LE1LD_1RE---_0LG0RF_1RB0RA_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_06 : ~halts (TM_from_str "1RB1RE_0LC0RD_---1LD_1LE1RD_1LF0LB_1LA1RG_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LD_---1RD_1RE1LD_1RF0RB_1RA1LG_0RD0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_07 : ~halts (TM_from_str "1RB1RE_0LC0RD_0LE0RD_0RC1RA_1LF---_1LG1RF_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LD_0RE0LD_0LC1LA_1RF---_1RG1LF_0LC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_08 : ~halts (TM_from_str "1RB1RE_0LC0RD_1LA1LB_0RE1RF_---1LC_0RB0RG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LD_1RA1RB_0LE1LF_---1RC_0LB0LG_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_09 : ~halts (TM_from_str "1RB1RE_0LC0RD_1LA1LB_0RE1RF_---1LC_0RB0RG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LD_1RA1RB_0LE1LF_---1RC_0LB0LG_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_10 : ~halts (TM_from_str "1RB1RE_0LC0RD_1RA1LD_1LC0LF_---0RA_1LD1LG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LD_1LA1RD_1RC0RF_---0LA_1RD1RG_1LC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_11 : ~halts (TM_from_str "1RB1RE_0LC0RE_---1LD_1RB0LF_1RA0LB_1LG0LE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LE_---1RD_1LB0RF_1LA0RB_1RG0RE_1LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_12 : ~halts (TM_from_str "1RB1RE_0LC0RE_0LD1LC_1LA1LF_0RA1LB_1LG---_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LE_0RD1RC_1RA1RF_0LA1RB_1RG---_1RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_13 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LA0RD_1LB0LD_0RA0LF_1LG1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LE_1RA0LD_1RB0RD_0LA0RF_1RG1RC_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_14 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LC_---1RA_1LF1RB_1LG0LB_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LE_1LD1RC_---1LA_1RF1LB_1RG0RB_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_15 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LA1RD_1LD0LE_1RF0LC_1RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1RA1LD_1RD0RE_1LF0RC_1LA1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_16 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LD1LC_1RE0LA_1RA0LF_1RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1RD1RC_1LE0RA_1LA0RF_1LG1RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_17 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LD1RC_1RB0LE_1RF0LC_1RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1RD1LC_1LB0RE_1LF0RC_1LA1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_18 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LG1RD_1LD0LE_1RA1LC_0RD0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1RG1LD_1RD0RE_1LA1RC_0LD0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_19 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RA0LD_1LC1LF_1RC1RD_1RG0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1LA0RD_1RC1RF_1LC1LD_1LG0RE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1585_20 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RB1LD_1RA0LD_1LD---_1RG0LA_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1LB1RD_1LA0RD_1RD---_1LG0RA_0RG0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1585_21 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RB1LD_1RA0LD_1LD---_1RG0LE_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1LB1RD_1LA0RD_1RD---_1LG0RE_0RG0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_22 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LC_1RG1LE_1RA0LE_0LD1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1LD1RC_1LG1RE_1LA0RE_0RD1LD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_23 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LC_1RG1LE_1RA0LE_0LF1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1LD1RC_1LG1RE_1LA0RE_0RF1LD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1585_24 : ~halts (TM_from_str "1RB1RE_0LC0RG_0LF1RD_1LA0RC_0RA1LC_0LE1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_0RF1LD_1RA0LC_0LA1RC_0RE1RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
