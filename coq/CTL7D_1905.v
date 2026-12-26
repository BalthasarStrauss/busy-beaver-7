(* CTL7D_1905.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1905) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_00 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1LF1LE_1LD0LE_0RG1RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_1RF1RE_1RD0RE_0LG1LG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_01 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1LF1LE_1LD0LE_0RG1RG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_1RF1RE_1RD0RE_0LG1LG_1LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_02 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1RA1LE_1LD0LE_0RG1RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_1LA1RE_1RD0RE_0LG1LG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_03 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1RA1LE_1RD0LE_0LC0RG_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_1LA1RE_1LD0RE_0RC0LG_1RE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_04 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1RA1LE_1RD0LE_0RE0RG_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_1LA1RE_1LD0RE_0LE0LG_1RE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_05 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LD_1RA1LE_1LD0LC_0RG1RA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RD_1LA1RE_1RD0RC_0LG1LA_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_06 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RD_1LE0LC_1RA0RA_1RG0LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LD_1RE0RC_1LA0LA_1LG0RG_1LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_07 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RD_1LE0LC_1RA1LD_1LF0RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LD_1RE0RC_1LA1RD_1RF0LG_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_08 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RG_0LF0LE_1LG1LC_1RF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LG_0RF0RE_1RG1RC_1LF0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_09 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RG_0LF0LE_1RG0LD_1LG0RC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LG_0RF0RE_1LG0RD_1RG0LC_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_10 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0LC_0RE0RF_1LF1RD_0LG0RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD0RC_0LE0LF_1RF1LD_0RG0LA_1RC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_11 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0LC_1LE0RA_1LC1LE_1RG0LF_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD0RC_1RE0LA_1RC1RE_1LG0RF_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_12 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0LC_1LE0RA_1LC1LE_1RG0LF_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD0RC_1RE0LA_1RC1RE_1LG0RF_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_13 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0LF_1RE0RC_0LA1RB_1LC0LG_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD0RF_1LE0LC_0RA1LB_1RC0RG_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_14 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0LG_1LE0RE_0RA1LE_1LC0LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD0RG_1RE0LE_0LA1RE_1RC0RG_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_15 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0LG_1LE1RE_0RC0RA_1LC0RD_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD0RG_1RE1LE_0LC0LA_1RC0LD_0RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1905_16 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1LE_1LC1RG_1RG1LF_1LC0LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD1RE_1RC1LG_1LG1RF_1RC0RE_1LA0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_17 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RG_1LE1RA_1LF0LF_0LG0LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD1LG_1RE1LA_1RF0RF_0RG0RE_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_18 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD---_1RA0LE_1LG1LD_0RD0LD_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD---_1LA0RE_1RG1RD_0LD0RD_0LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_19 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LE_1RA0LC_0LC1LC_0RD0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RE_1LA0RC_0RC1RC_0LD0LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_20 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LE_1RA0LC_1LC1LC_0RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RE_1LA0RC_1RC1RC_0LD1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_21 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LE_1RA0LC_1LC1LC_0RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RE_1LA0RC_1RC1RC_0LD1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_22 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LG_0LE0LD_1LA1LC_0RA---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RG_0RE0RD_1RA1RC_0LA---_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_23 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LG_0LE0LD_1LA1LC_0RA---_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RG_0RE0RD_1RA1RC_0LA---_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1905_24 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD1LD_1LE0LC_1RA0LD_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD1RD_1RE0RC_1LA0RD_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
