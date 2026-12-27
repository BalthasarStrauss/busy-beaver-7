(* CTL7D_2437.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2437) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1RD_1LA1LD_0RB1LA_0RD---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1LD_1RA1RD_0LB1RA_0LD---_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0RC_1RE---_1LF1RE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD0LC_1LE---_1RF1LE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_02 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD0LB_1RF1RE_0RD0RG_1LE---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD0RB_1LF1LE_0LD0LG_1RE---_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_03 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LF1LD_1RE1LC_0RA1RF_0RA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0RF1RD_1LE1RC_0LA1LF_0LA1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2437_04 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RE_1LF0LC_0RF0LC_0LA0RC_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LE_1RF0RC_0LF0RC_0RA0LC_0RB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LA_0RE0LD_0LF---_1LG1RF_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RA_0LE0RD_0RF---_1RG1LF_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_06 : ~halts (TM_from_str "1RB0LG_1RC1LG_0RD1RE_1LB1RC_0RF1RD_1LD---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RG_0LD1LE_1RB1LC_0LF1LD_1RD---_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_07 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD1RF_1RA0LE_1LA0LC_1LE0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD1LF_1LA0RE_1RA0RC_1RE0LD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_08 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD0LA_1RE0LC_1RF0RD_1RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1RC_1RD0RA_1LE0RC_1LF0LD_1LA0LG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_09 : ~halts (TM_from_str "1RB0RA_0LB1RC_1LD1LF_1LE0LD_1LA1LG_1RG1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1LC_1RD1RF_1RE0RD_1RA1RG_1LG1LA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_10 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE0RF_1RD---_1RA1LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE0LF_1LD---_1LA1RG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_11 : ~halts (TM_from_str "1RB0RA_0LC0LE_1RG0LD_1RE1LB_1RA1LF_1LF1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_1LG0RD_1LE1RB_1LA1RF_1RF1RC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_12 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LC1LD_1LE0LF_0RB---_1RF0RG_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_1RC1RD_1RE0RF_0LB---_1LF0LG_0RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_13 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LF1LD_1RE1LC_0LC0RF_1RA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LD_1RF1RD_1LE1RC_0RC0LF_1LA0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_14 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA0LD_0RE1LC_1LB1RA_0RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LF_1LA0RD_0LE1RC_1RB1LA_0LE0LG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_15 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LC0RD_1RA0LE_1RF0LD_1LE0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RC0LD_1LA0RE_1LF0RD_1RE0LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_16 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0RF_1LE1RA_1RD0LF_1RG0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD0LF_1RE1LA_1LD0RF_1LG0RE_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_17 : ~halts (TM_from_str "1RB0RA_0RC1RF_1RD0LD_1LE0RB_1RA0LF_1LC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LF_1LD0RD_1RE0LB_1LA0RF_1RC1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2437_18 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD0LC_1LE0LG_1RA0LD_0LC0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1RD0RC_1RE0RG_1LA0RD_0RC0LD_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_19 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF1RD_1RG1LE_1RD0LC_0LE0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF1LD_1LG1RE_1LD0RC_0RE0RB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_20 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RE0LD_0LC1LC_0RC1RF_1LG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1LE0RD_0RC1RC_0LC1LF_1RG---_1LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE1RF_0LB0LE_1RG---_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE1LF_0RB0RE_1LG---_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_22 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RB0LD_0LB1LF_0RD---_0RF0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1LB0RD_0RB1RF_0LD---_0LF0LG_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_23 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RD1LD_1RB0LC_0RF1RF_1RA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1LD1RD_1LB0RC_0LF1LF_1LA0RG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2437_24 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1RF_1LE0LE_1RF0LD_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD1LF_1RE0RE_1LF0RD_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
