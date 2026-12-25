(* CTL7D_474.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 474) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_474_00 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_0LE0LC_1RB0LC_1RA---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LF_0RE0RC_1LB0RC_1LA---_1RA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_01 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RG_1LE1LD_1LF0LC_1LA---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LG_1RE1RD_1RF0RC_1RA---_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RG_1LE1LD_1LG0LF_1LD---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LG_1RE1RD_1RG0RF_1RD---_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_03 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RG_1LE1LD_1RC0LF_1LD---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LG_1RE1RD_1LC0RF_1RD---_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1LA_1RD1LE_1LF0LF_1RB1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1RA_1LD1RE_1RF0RF_1LB1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_05 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1LC_1LE0RE_1LG0RF_---1RA_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1RC_1RE0LE_1RG0LF_---1LA_1RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_06 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RE_1RC0LG_1RF---_1RC0RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LE_1LC0RG_1LF---_1LC0LD_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_07 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RF_1LE0LD_0LF1RE_1LA1RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LF_1RE0RD_0RF1LE_1RA1LC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_08 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RF_1LE0LD_0LF1RE_1LA1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LF_1RE0RD_0RF1LE_1RA1LC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_09 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RG_1LE0LD_0LF1RE_1LA1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LG_1RE0RD_0RF1LE_1RA1LC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_10 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RG_1LE0LD_0LG1RF_1LD1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LG_1RE0RD_0RG1LF_1RD1LF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_11 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RG_1LE0LD_1LF1RE_0RA0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LG_1RE0RD_1RF1LE_0LA0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_12 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LC_0RE---_1LF1RF_1LG0RB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RC_0LE---_1RF1LF_1RG0LB_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_13 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_0LE0LA_1LB1RF_1LF0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_0RE0RA_1RB1LF_1RF0RE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_14 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_0LE0LF_1LB0RF_1LD0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_0RE0RF_1RB0LF_1RD0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_15 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE0LA_---0LF_1LB0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE0RA_---0RF_1RB0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_16 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE0LA_---0LF_1LB1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE0RA_---0RF_1RB1LD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_17 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE0LA_0LC0LF_1LB0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE0RA_0RC0RF_1RB0LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_18 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE0LA_0LF0LF_1LB0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE0RA_0RF0RF_1RB0LD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_19 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE0LA_0LF1LE_0RA0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE0RA_0RF1RE_0LA0LC_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_20 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE0LA_0LF1LE_0RB0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE0RA_0RF1RE_0LB0LC_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_21 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE0LA_0RF1LE_1LB0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE0RA_0LF1RE_1RB0RF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_22 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE0LA_1LB1RF_1LF0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE0RA_1RB1LF_1RF0RE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_23 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE0LA_1LE0LF_1LB1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE0RA_1RE0RF_1RB1LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_474_24 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LG_1LE---_0LA1RF_0LA1LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD0RG_1RE---_0RA1LF_0RA1RC_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
