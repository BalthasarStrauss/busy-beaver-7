(* CTL7D_1970.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1970) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_00 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RC_1LE1RF_1RC1LD_0LC0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1LC_1RE1LF_1LC1RD_0RC0LA_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_01 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RC_1LE1RF_1RC1LD_1LE0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1LC_1RE1LF_1LC1RD_1RE0LA_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_02 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RC_1LE1RF_1RC1LD_1LF0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1LC_1RE1LF_1LC1RD_1RF0LA_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_03 : ~halts (TM_from_str "1RB1RG_0RC0LA_1RD0LE_1RE0LF_1LC1LB_---1RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RA_1LD0RE_1LE0RF_1RC1RB_---1LA_1RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_04 : ~halts (TM_from_str "1RB1RG_0RC0LA_1RD0LE_1RE0RF_1LC1LB_0LF1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RA_1LD0RE_1LE0LF_1RC1RB_0RF1LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_05 : ~halts (TM_from_str "1RB1RG_0RC0LA_1RD1LE_0LC---_1LF0LC_1RA0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RA_1LD1RE_0RC---_1RF0RC_1LA0RE_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1970_06 : ~halts (TM_from_str "1RB1RG_0RC0LA_1RD1RE_1LE0RA_1RA0LF_0LE1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RA_1LD1LE_1RE0LA_1LA0RF_0RE1RE_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_07 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD1LE_1RE1RA_1RF0LD_1LC0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD1RE_1LE1LA_1LF0RD_1RC0LD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_08 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD---_0RE0LG_0RF1RE_1LC1RA_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD---_0LE0RG_0LF1LE_1RC1LA_1LE0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_09 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RA_1LE0LC_0RA0RF_1RD1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LA_1RE0RC_0LA0LF_1LD1RC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_10 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RA_1LE0LC_1RF0LB_1RD1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LA_1RE0RC_1LF0RB_1LD1RC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_11 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RA_1LE0LC_1RF0RF_1RD1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LA_1RE0RC_1LF0LF_1LD1RC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_12 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_1LB1RA_0RA1RF_1LC0RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LE_1RB1LA_0LA1LF_1RC0LF_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_13 : ~halts (TM_from_str "1RB1RG_0RC0LB_1RD1RF_1RE0LE_1LB1LC_0RA1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1LD1LF_1LE0RE_1RB1RC_0LA1RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_14 : ~halts (TM_from_str "1RB1RG_0RC0LC_0LD1RA_1LE1LF_1LF0RD_1LA0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_0RD1LA_1RE1RF_1RF0LD_1RA0RE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1970_15 : ~halts (TM_from_str "1RB1RG_0RC0LC_0RD0LF_1RE1RC_1LC0LA_0LE0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_0LD0RF_1LE1LC_1RC0RA_0RE0RC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_16 : ~halts (TM_from_str "1RB1RG_0RC0LC_1RD1RA_1LE1LD_0LF0LE_0RA1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_1LD1LA_1RE1RD_0RF0RE_0LA1LD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_17 : ~halts (TM_from_str "1RB1RG_0RC0LD_0RD---_1RE1LD_1LB1RF_1RA0LF_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_0LD---_1LE1RD_1RB1LF_1LA0RF_0RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_18 : ~halts (TM_from_str "1RB1RG_0RC0LD_0RD0LF_1RE1RA_1LC0RF_1LE0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_0LD0RF_1LE1LA_1RC0LF_1RE0RF_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_19 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LA---_0LE1LD_1LF0LA_1RA1RE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RA---_0RE1RD_1RF0RA_1LA1LE_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_20 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LA0RA_0LA1LE_0LA0LF_1LD1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RA0LA_0RA1RE_0RA0RF_1RD1RF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_21 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LA1RE_1RB1LE_1RF1LD_---0RA_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RA1LE_1LB1RE_1LF1RD_---0LA_0LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_22 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LB1LC_0LE0LD_1RE0RF_1RA0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RB1RC_0RE0RD_1LE0LF_1LA0RC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_23 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RC_0LE0LA_---0LF_0LG0RA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1LC_0RE0RA_---0RF_0RG0LA_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1970_24 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RE_1RB1LE_1RF1LD_---0RA_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1LE_1LB1RE_1LF1RD_---0LA_0LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
