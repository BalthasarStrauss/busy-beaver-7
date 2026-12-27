(* CTL7D_3725.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3725) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_00 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD1LF_1LE0RC_1RA0RF_0LC1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD1RF_1RE0LC_1LA0LF_0RC1RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_01 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD0RD_0LE0LF_1RF1RC_1RA0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD0LD_0RE0RF_1LF1LC_1LA0RA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3725_02 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0RA_0LD1LE_0LA1RF_0RE0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD0LA_0RD1RE_0RA1LF_0LE0RD_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_03 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1LE_1RC0RF_0LC0LF_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD1RE_1LC0LF_0RC0RF_1LG0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_04 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0LF_1RB0LE_1RA0LD_1RG0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD0RF_1LB0RE_1LA0RD_1LG0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_05 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD1LE_1LC---_1LF0LC_0RA0LE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1LD1RE_1RC---_1RF0RC_0LA0RE_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_06 : ~halts (TM_from_str "1RB1RG_1LC---_0LA0LD_1RE0LA_0RF0RG_0RB1RE_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RA0RD_1LE0RA_0LF0LG_0LB1LE_0RC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_07 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_1LE0LA_1LF0RF_1LC0RC_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LA0RD_1RE0RA_1RF0LF_1RC0LC_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_08 : ~halts (TM_from_str "1RB1RG_1LC---_1RE1RD_1RB1RC_1RF1LE_1LG0LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE1LD_1LB1LC_1LF1RE_1RG0RF_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_09 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LB_0RA0LE_1RF0RE_1RC0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RB_0LA0RE_1LF0LE_1LC0LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_10 : ~halts (TM_from_str "1RB1RG_1LC0LF_1LF0LD_0LE0LC_1RA1LD_0RA1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1RF0RD_0RE0RC_1LA1RD_0LA1LF_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3725_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_1LE---_0RF0LB_1LC1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA0RD_1RE---_0LF0RB_1RC1RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA1RD_1LC1LE_1LD0LF_1LG---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA1LD_1RC1RE_1RD0RF_1RG---_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE0LD_1RA1RF_0RA0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_1LE0RD_1LA1LF_0LA0LC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RF0LD_1RA0LC_1RF1RD_0LE1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0LF0RD_1LA0RC_1LF1LD_0RE1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_15 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_0RA0RF_---0LG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_0LA0LF_---0RG_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_16 : ~halts (TM_from_str "1RB1RG_1LC1RC_---1LD_0LE0LD_1RF0LA_1RF0RA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_---1RD_0RE0RD_1LF0RA_1LF0LA_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_17 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_0LE0LF_1RE0RF_1RA0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_0RE0RF_1LE0LF_1LA0RD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_18 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LA_0LE0LD_1LF1LE_1RA0RE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RA_0RE0RD_1RF1RE_1LA0LE_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_19 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RA_0LE0LD_1LF1LE_1RA0RE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LA_0RE0RD_1RF1RE_1LA0LE_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_20 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD1RB_1LE0LD_1LF1LE_1LG0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD1LB_1RE0RD_1RF1RE_1RG0LC_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_21 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1LB_1LE---_0RA0LF_0RE0LC_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD1RB_1RE---_0LA0RF_0LE0RC_1LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_22 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LE_1LC0RA_1RC1LC_0RC1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD0RE_1RC0LA_1LC1RC_0LC1RD_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3725_23 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0RA_0RE1RE_1LE1RB_0RC0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD0LA_0LE1LE_1RE1LB_0LC0RB_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3725_24 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0LD_0LE1LC_1RF1LD_1RG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD0RD_0RE1RC_1LF1RD_1LG---_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
