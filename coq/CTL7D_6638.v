(* CTL7D_6638.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6638) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_00 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LE0LD_1LA1LB_1RG1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0LA_1RE0RD_1RA1RB_1LG1RE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_01 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1RG_0LE0LE_1LF1LC_1RA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1LG_0RE0RE_1RF1RC_1LA0RC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6638_02 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD---_1RE1RD_1LF0RD_0LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD---_1LE1LD_1RF0LD_0RA0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_03 : ~halts (TM_from_str "1RB1LC_0LA0RC_0RD0LE_1RD1RA_1RD0LF_---1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LC_0LD0RE_1LD1LA_1LD0RF_---1RG_1RB0RG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD0LC_0RB1RE_0RF0LA_1LG0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RD0RC_0LB1LE_0LF0RA_1RG0LG_1RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_05 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_1RE0LC_1LF1RE_1RG0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RA_1LE0RC_1RF1LE_1LG0LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LA_0RC1RE_1RD1RF_1RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RA_0LC1LE_1LD1LF_1LG1LC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_07 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD1RG_1RE0LF_1LE0RA_0LB1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1LD1LG_1LE0RF_1RE0LA_0RB1RD_0LE---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_08 : ~halts (TM_from_str "1RB1LD_0LC0RD_---0RD_1RE0LG_1RF1LE_0LD0RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_---0LD_1LE0RG_1LF1RE_0RD0LC_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6638_09 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RD1LB_1RF0RE_---0RA_0LC1RA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_1LD1RB_1LF0LE_---0LA_0RC1LA_1RE1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_10 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RG_0LA0LE_1LG0LF_1LG0RA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0LG_0RA0RE_1RG0RF_1RG0LA_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_11 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD0RF_1LA0LA_---1LF_0RG0LD_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD0LF_1RA0RA_---1RF_0LG0RD_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6638_12 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RD1LB_0LC1RA_1RD0RF_---0RA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LD1RB_0RC1LA_1LD0LF_---0LA_1RF0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_13 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RB_0LA0RF_0LB1LE_1RG1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1LD0LB_0RA0LF_0RB1RE_1LG1LC_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_14 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LA_1RE0LC_1LC0RE_1RA0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RA_1LE0RC_1RC0LE_1LA0RE_1LD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_15 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RE_1LD1RC_0RG0LA_1LC0LF_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LE_1RD1LC_0LG0RA_1RC0RF_1RF0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_16 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RG1LA_0RF0RE_1RF0LC_1RA0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1LG1RA_0LF0LE_1LF0RC_1LA0LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6638_17 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE0RD_0RA1RC_1LF0LB_1LG0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RE0LD_0LA1LC_1RF0RB_1RG0LF_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_18 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1LE0LG_0LC0RC_0RA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1RE0RG_0RC0LC_0LA0RC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_19 : ~halts (TM_from_str "1RB1RA_1RC1LG_1RD0RA_0LE0RB_---1LF_1RC0LF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1LD0LA_0RE0LB_---1RF_1LC0RF_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_20 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LD0LB_0RA1LB_0RF0RG_1RC0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1RD0RB_0LA1RB_0LF0LG_1LC0LC_---0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6638_21 : ~halts (TM_from_str "1RB1RC_1LC1RA_1LE0RD_---0RB_0LF0LG_1LG0LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1RE0LD_---0LB_0RF0RG_1RG0RG_1LB0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_22 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD0LG_1LE0RA_1RB1LF_0LA---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD0RG_1RE0LA_1LB1RF_0RA---_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_23 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD1RD_0LE0RC_1RF0LD_1RB1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD1LD_0RE0LC_1LF0RD_1LB1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6638_24 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RG_0LB0RE_1LF1RD_0LA0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RA0LG_0RB0LE_1RF1LD_0RA0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
