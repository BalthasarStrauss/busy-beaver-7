(* CTL7D_094.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 94) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_00 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LC1RA_0RE0LE_1LF0RG_0LA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1RC1LA_0LE0RE_1RF0LG_0RA0RE_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_094_01 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LD0LG_0LE0LC_0RA1LF_1LG---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1RD0RG_0RE0RC_0LA1RF_1RG---_0LA1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_094_02 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LD---_1RE1RA_1LG0LF_1RG1LE_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LD_1RD---_1LE1LA_1RG0RF_1LG1RE_0LD1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_03 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF0LF_0RG0RD_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF0RF_0LG0LD_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_04 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF0LF_0RG1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF0RF_0LG1RE_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_05 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF0LF_0RG1LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF0RF_0LG1RE_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_06 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF0LF_0RG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF0RF_0LG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_094_07 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF0LF_0RG1LF_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF0RF_0LG1RF_1LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_08 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1LF_0RG0RD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1RF_0LG0LD_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_09 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1LF_0RG1LE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1RF_0LG1RE_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_10 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1LF_0RG1LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1RF_0LG1RE_1LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_11 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1LF_0RG1LF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1RF_0LG1RF_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_12 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1LF_0RG1LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1RF_0LG1RG_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_13 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG0RD_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG0LD_1RD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_14 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG0RD_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG0LD_1RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_15 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG0RD_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG0LD_1RF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_16 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG0RD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG0LD_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_17 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RE_1LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_094_18 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LF_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RF_1RD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_19 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RF_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_20 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LF_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RF_1RF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_21 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_22 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RG_1RD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_23 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LG_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RG_1RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_24 : ~halts (TM_from_str "1RB0RD_1LC---_0LD0LC_0RE0LB_1RF1RA_0RG1LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD0RC_0LE0RB_1LF1LA_0LG1RG_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
