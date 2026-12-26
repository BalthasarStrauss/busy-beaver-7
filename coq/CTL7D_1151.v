(* CTL7D_1151.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1151) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD---_0RE0RG_1LF1RB_1LA0LA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD---_0LE0LG_1RF1LB_1RA0RA_1LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_01 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD---_1LB0RE_0LB1RA_0LE1LG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD---_1RB0LE_0RB1LA_0RE1RG_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_02 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LD0RD_0LE0RA_1LA1LA_1LG0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RD0LD_0RE0LA_1RA1RA_1RG0LG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_03 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD1RA_1LE0LE_0LA1LE_0RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_0RD1LA_1RE0RE_0RA1RE_0LG1RF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_04 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD0RA_1LE---_1RE1LF_1LG0LC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1LD0LA_1RE---_1LE1RF_1RG0RC_0RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_05 : ~halts (TM_from_str "1RB0LF_0RC1RF_0RD1RG_1RE1RA_1LF1LA_0LA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0LD1LG_1LE1LA_1RF1RA_0RA0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_06 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RB1RF_1LC1LA_0RD0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LB1LF_1RC1RA_0LD0RG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_07 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RA1RD_1RE1RD_1LF1LG_1LA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0LA1LD_1LE1LD_1RF1RG_1RA0RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1151_08 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RE1LA_---1RE_0RF1RE_1LB0LG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_1LE1RA_---1LE_0LF1LE_1RB0RG_0LE1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_09 : ~halts (TM_from_str "1RB0LF_1LC0LE_0LD1LC_1RA0LA_1RA0RE_0LG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0RD1RC_1LA0RA_1LA0LE_0RG0LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0RD_0RA1RC_1LF1LG_1LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0LD_0LA1LC_1RF1RG_1RA0RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1RD_1RE0LC_1RC0RG_1LA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1LD_1LE0RC_1LC0LG_1RA0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RD1RC_1LE0RG_0LF0LF_1LA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LD1LC_1RE0LG_0RF0RF_1RA0RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1RD_0LG0LE_1RA1LE_1RC1LF_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_---1LD_0RG0RE_1LA1RE_1LC1RF_0LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RG1RE_1LF0RA_0LC1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LG1LE_1RF0LA_0RC1RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_15 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB1LA_1LA---_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0RD_0LB1RA_1RA---_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_16 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RD_1RC1LD_1LA1LE_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0LD_1LC1RD_1RA1RE_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1151_17 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RF1LA_0RG1RE_1LA---_0RB0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LF1RA_0LG1LE_1RA---_0LB0RC_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA1LG_1RA0LB_1LE0RG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA1RG_1LA0RB_1RE0LG_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_19 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0LD_1LE0LG_1RB1RF_0RB0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RA0RD_1RE0RG_1LB1LF_0LB0RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_20 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_1RB0LG_---1RA_1LB0RB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RC_1LB0RG_---1LA_1RB0LB_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_21 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LC_0LE0LA_1RE1LB_1RB0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RC_0RE0RA_1LE1RB_1LB0LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_22 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD1RC_0LE0RB_1RD1LA_1RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD1LC_0RE0LB_1LD1RA_1LG0RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_23 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LA0LD_0LE0RD_1RE0RA_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RA0RD_0RE0LD_1LE0LA_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1151_24 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RA0LD_1LE1LD_0LF1LG_1RC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LA0RD_1RE1RD_0RF1RG_1LC1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
