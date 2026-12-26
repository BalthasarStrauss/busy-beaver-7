(* CTL7D_1557.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1557) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_00 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RD0LB_1RF0RA_0LD0LC_1RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LD0RB_1LF0LA_0RD0RC_1LG0LB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_01 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RG0RA_1LE1RC_1LB1LF_1LE0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LG0LA_1RE1LC_1RB1RF_1RE0LE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_02 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RG0RA_1LE1RC_1LB1LF_1LE1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LG0LA_1RE1LC_1RB1RF_1RE1RE_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_03 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LA0RA_0RE0RG_1LD1LF_0LB---_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RA0LA_0LE0LG_1RD1RF_0RB---_1RE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1557_04 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LA1RC_0RE1RF_1LF0RG_1LD0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RA1LC_0LE1LF_1RF0LG_1RD0RB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_05 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LD0LB_0LE0LD_1RE0RF_1LC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RD0RB_0RE0RD_1LE0LF_1RC1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1557_06 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LD1LC_0RE0LF_1RA0RG_0LC0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RD1RC_0LE0RF_1LA0LG_0RC0LE_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_07 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA1LB_0RB1RE_0RG0RA_0LB0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LA1RB_0LB1LE_0LG0LA_0RB0RB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_08 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA1LB_1RE0RA_0RF1RG_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LA1RB_1LE0LA_0LF1LG_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_09 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA1LB_1RE0RA_0RF1RG_1RA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LA1RB_1LE0LA_0LF1LG_1LA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_10 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RC0LD_1RE0LB_1RA1RG_1RF1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LC0RD_1LE0RB_1LA1LG_1LF1RB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_11 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RD1LD_0LE1RF_0RA0RG_0RE0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LD1RD_0RE1LF_0LA0LG_0LE0RB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_12 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RG1RA_1RE---_1LF0RB_0LA0LB_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LG1LA_1LE---_1RF0LB_0RA0RB_0RA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_13 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0LB_1RE1RF_---0RA_0RG1LA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1RD0RB_1LE1LF_---0LA_0LG1RA_1LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_14 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0LD_1RE0LC_1LF0RG_0LE1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1RD0RD_1LE0RC_1RF0LG_0RE1LF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_15 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD1LB_0RE0RA_0LE1RA_0RG1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1RD1RB_0LE0LA_0RE1LA_0LG1RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_16 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_1RE0RA_0RG0RC_0LB1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_1LE0LA_0LG0LC_0RB1LB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_17 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_1RE1RA_0RG0RC_0LB1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_1LE1LA_0LG0LC_0RB1LB_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_18 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LB_0RA1RE_0RB0LB_1LG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RB_0LA1LE_0LB0RB_1RG0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_19 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LB_0RA1RE_0RG0LB_0LE0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RB_0LA1LE_0LG0RB_0RE0RC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_20 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LB_0RA1RE_1RG0LB_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RB_0LA1LE_1LG0RB_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_21 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LB_0RE0RA_0LA1RA_1LC1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RB_0LE0LA_0RA1LA_1RC1RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_22 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LB_0RE0RA_0LE1RA_1LC1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RB_0LE0LA_0RE1LA_1RC1RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_23 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LB_1RA1RE_0RG0RD_0LE0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RB_1LA1LE_0LG0LD_0RE0RC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1557_24 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LB_1RE0RA_0RF1RG_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RB_1LE0LA_0LF1LG_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
