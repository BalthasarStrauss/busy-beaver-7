(* CTL7D_1554.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1554) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_00 : ~halts (TM_from_str "1RB1RD_1LB1RC_1RE0LD_1RF0LC_1LC1RG_0RA0RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1LC_1LE0RD_1LF0RC_1RC1LG_0LA0LF_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_01 : ~halts (TM_from_str "1RB1RD_1LC---_0RE0RA_1LE1RC_0LF1LF_0RG0LE_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0LE0LA_1RE1LC_0RF1RF_0LG0RE_1LD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_02 : ~halts (TM_from_str "1RB1RD_1LC---_0RE0RA_1LE1RC_0LG1LF_1LE0LE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0LE0LA_1RE1LC_0RG1RF_1RE0RE_1LB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_03 : ~halts (TM_from_str "1RB1RD_1LC---_0RF0LD_1LE0RE_1RF0LG_0RA1LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0LF0RD_1RE0LE_1LF0RG_0LA1RG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_04 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0RA_1LE1RC_0LF1LF_0RG0LE_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0LG0LA_1RE1LC_0RF1RF_0LG0RE_0RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_05 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0RA_1LE1RC_0LF1LF_0RG0LE_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0LG0LA_1RE1LC_0RF1RF_0LG0RE_1LD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_06 : ~halts (TM_from_str "1RB1RD_1LC---_1LC0RA_1LE0LG_0LF1LD_1RC0LE_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RC0LA_1RE0RG_0RF1RD_1LC0RE_0RF1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_07 : ~halts (TM_from_str "1RB1RD_1LC---_1LC0RA_1LE1RC_0LF1LF_0RG0LE_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RC0LA_1RE1LC_0RF1RF_0LG0RE_1LD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_08 : ~halts (TM_from_str "1RB1RD_1LC---_1LC0RA_1LE1RC_0LG1LF_1LE0LE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RC0LA_1RE1LC_0RG1RF_1RE0RE_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_09 : ~halts (TM_from_str "1RB1RD_1LC---_1LC0RA_1LE1RC_0LG1LF_1LE0LE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RC0LA_1RE1LC_0RG1RF_1RE0RE_1LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_10 : ~halts (TM_from_str "1RB1RD_1LC---_1LD0LC_1LE0LA_1RF1RG_1RC1LG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RD0RC_1RE0RA_1LF1LG_1LC1RG_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_11 : ~halts (TM_from_str "1RB1RD_1LC---_1LD0LD_1RE0RG_1LF0RE_0LA0LB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RD0RD_1LE0LG_1RF0LE_0RA0RB_0RC0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_12 : ~halts (TM_from_str "1RB1RD_1LC---_1LE0RA_1LE0RA_0LF1LD_0LG0RC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RE0LA_1RE0LA_0RF1RD_0RG0LC_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_13 : ~halts (TM_from_str "1RB1RD_1LC---_1LE0RA_1LE0RF_0LF0LB_1RG0LC_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RE0LA_1RE0LF_0RF0RB_1LG0RC_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1554_14 : ~halts (TM_from_str "1RB1RD_1LC---_1LE1LD_1RE0RE_0RA0LF_1LC0LG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RE1RD_1LE0LE_0LA0RF_1RC0RG_1RE0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_15 : ~halts (TM_from_str "1RB1RD_1LC---_1LE1RA_0RB1RC_1LF0LF_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RE1LA_0LB1LC_1RF0RF_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_16 : ~halts (TM_from_str "1RB1RD_1LC---_1LF0RA_0RE0LF_1LB0RA_0LG0LD_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RF0LA_0LE0RF_1RB0LA_0RG0RD_1LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_17 : ~halts (TM_from_str "1RB1RD_1LC---_1LF0RD_0RE0RE_1RC0RG_1LE1LB_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RF0LD_0LE0LE_1LC0LG_1RE1RB_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_18 : ~halts (TM_from_str "1RB1RD_1LC---_1LF0RD_1LC1RE_1RC0RG_1LE1LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RF0LD_1RC1LE_1LC0LG_1RE1RG_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_19 : ~halts (TM_from_str "1RB1RD_1LC---_1LG0RA_1LE1RC_0LF1LF_0RG0LE_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RG0LA_1RE1LC_0RF1RF_0LG0RE_0RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_20 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1LC_0RF0RE_1RD0RG_1LG0RA_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LA1RC_0LF0LE_1LD0LG_1RG0LA_0RG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1554_21 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1LC_0RG1RE_1RC0RF_0RD0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LA1RC_0LG1LE_1LC0LF_0LD0RG_1RF1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_22 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1LD_1RE0LF_0LC0RC_1RB1LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LA1RD_1LE0RF_0RC0LC_1LB1RG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_23 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1LD_1RE0LF_0LC0RC_1RB1LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LA1RD_1LE0RF_0RC0LC_1LB1RG_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1554_24 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1LD_1RE1RF_0RC0RF_1LG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LA1RD_1LE1LF_0LC0LF_1RG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
