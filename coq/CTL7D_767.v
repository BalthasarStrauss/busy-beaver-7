(* CTL7D_767.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 767) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_00 : ~halts (TM_from_str "1RB0RG_1LC---_0LD1LC_0LE1LF_1RE0RC_0RC0LA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RD1RC_0RE1RF_1LE0LC_0LC0RA_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_01 : ~halts (TM_from_str "1RB0RG_1LC---_0LE1LD_1LB0LE_1LF0LF_1RA0LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RE1RD_1RB0RE_1RF0RF_1LA0RE_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_02 : ~halts (TM_from_str "1RB0RG_1LC---_0RD1RC_1RE0LD_1LF1RA_1LD1LF_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LD1LC_1LE0RD_1RF1LA_1RD1RF_0RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_03 : ~halts (TM_from_str "1RB0RG_1LC---_0RF0RD_0LD1LE_1LF1RA_1LG0LD_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LF0LD_0RD1RE_1RF1LA_1RG0RD_1LE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_04 : ~halts (TM_from_str "1RB0RG_1LC---_0RG1LD_1RE0LC_1RA0LF_1LC0LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LG1RD_1LE0RC_1LA0RF_1RC0RE_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_05 : ~halts (TM_from_str "1RB0RG_1LC---_1LD0LC_0RE0LF_1RA1RC_0RE1LG_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RD0RC_0LE0RF_1LA1LC_0LE1RG_1RE1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_06 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1LE1LD_0LF0LE_1RF0RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RD1RC_1RE1RD_0RF0RE_1LF0LG_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_07 : ~halts (TM_from_str "1RB0RG_1LC---_1LE0LD_0RD0LE_1LF0RC_1RG1LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RE0RD_0LD0RE_1RF0LC_1LG1RC_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_767_08 : ~halts (TM_from_str "1RB0RG_1LC---_1LE1LD_1RE1LC_1RF0LD_0RA1RF_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RE1RD_1LE1RC_1LF0RD_0LA1LF_1LF1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_09 : ~halts (TM_from_str "1RB0RG_1LC---_1LE1LD_1RE1RF_1RA1LF_1LE0LC_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RE1RD_1LE1LF_1LA1RF_1RE0RC_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_10 : ~halts (TM_from_str "1RB0RG_1LC---_1LF0LD_1RE0LC_0LF0RA_1LD1RG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RF0RD_1LE0RC_0RF0LA_1RD1LG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_11 : ~halts (TM_from_str "1RB0RG_1LC---_1LF0LD_1RE0LC_1LD0RA_0RF1LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RF0RD_1LE0RC_1RD0LA_0LF1RG_1RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_12 : ~halts (TM_from_str "1RB0RG_1LC---_1LF0LD_1RE0LC_1LD0RA_0RF1LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RF0RD_1LE0RC_1RD0LA_0LF1RG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_13 : ~halts (TM_from_str "1RB0RG_1LC---_1LF0LD_1RE0LC_1LD0RA_1LD1LF_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RF0RD_1LE0RC_1RD0LA_1RD1RF_1RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_14 : ~halts (TM_from_str "1RB0RG_1LC---_1LG0LD_1RE0LC_0LF0RA_1RG0RE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG0RD_1LE0RC_0RF0LA_1LG0LE_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_15 : ~halts (TM_from_str "1RB0RG_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_16 : ~halts (TM_from_str "1RB0RG_1LC---_1LG1LD_1LE1RD_0RF0LE_1LF1LB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG1RD_1RE1LD_0LF0RE_1RF1RB_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_767_17 : ~halts (TM_from_str "1RB0RG_1LC---_1LG1RD_1RF0RE_1RD0LG_0RC1RA_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG1LD_1LF0LE_1LD0RG_0LC1LA_0RE1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_18 : ~halts (TM_from_str "1RB0RG_1LC---_1RA0RD_1RF0LE_1LD0LA_1LG0RF_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LA0LD_1LF0RE_1RD0RA_1RG0LF_1LC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_19 : ~halts (TM_from_str "1RB0RG_1LC---_1RA1LD_0RE0LF_0LC1RC_1RE0LD_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LA1RD_0LE0RF_0RC1LC_1LE0RD_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_20 : ~halts (TM_from_str "1RB0RG_1LC---_1RA1LD_0RE0LF_1LC1RC_1LD0LD_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LA1RD_0LE0RF_1RC1LC_1RD0RD_1RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_21 : ~halts (TM_from_str "1RB0RG_1LC---_1RC1LD_1LB0LE_1LF0LF_1RA0LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LC1RD_1RB0RE_1RF0RF_1LA0RE_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_22 : ~halts (TM_from_str "1RB0RG_1LC---_1RD1LD_1LC1RE_0LF0LE_1RF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LD1RD_1RC1LE_0RF0RE_1LF0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_767_23 : ~halts (TM_from_str "1RB0RG_1LC---_1RD1RC_1LE1RA_0LA1LF_0LD1RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LD1LC_1RE1LA_0RA1RF_0RD1LA_1RD0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_767_24 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LF_1RA0RD_1RA1LD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LE0RD_1RC1RF_1LA0LD_1LA1RD_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
