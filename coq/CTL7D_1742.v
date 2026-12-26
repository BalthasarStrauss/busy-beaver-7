(* CTL7D_1742.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1742) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_00 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0LD_1LB1LD_0RF0RG_0RA1RE_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RE0RD_1RB1RD_0LF0LG_0LA1LE_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_01 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_1LB1LD_0RG0RF_0RC0LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_1RB1RD_0LG0LF_0LC0RF_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1742_02 : ~halts (TM_from_str "1RB---_1LC1RD_1LD0LC_1RE1LG_0RB1RF_1RE1RA_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RD0RC_1LE1RG_0LB1LF_1LE1LA_0RB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1742_03 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB0RG_0RF1RA_0RG0LD_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB0LG_0LF1LA_0LG0RD_1LD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_04 : ~halts (TM_from_str "1RB---_1LC1RE_1RB0LD_1RA0LC_0RF0LB_1RG1RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LB0RD_1LA0RC_0LF0RB_1LG1LB_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_05 : ~halts (TM_from_str "1RB---_1LC1RE_1RG0LD_1RA0LC_1RF0LD_1RA0RB_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG0RD_1LA0RC_1LF0RD_1LA0LB_1LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_0RE0LC_1RF1LB_0RA0RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_0LE0RC_1LF1RB_0LA0LG_0LB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_1RE0LC_0RD1RF_1LC0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_1LE0RC_0LD1LF_1RC0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_1RE0LC_0RG1RB_1RA1RG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_1LE0RC_0LG1LB_1LA1LG_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_09 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LF_1RE0RB_0LB0LD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RF_1LE0LB_0RB0RD_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_10 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_0LE0LC_1RE0RF_1LC1RA_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_0RE0RC_1LE0LF_1RC1LA_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_11 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_0LE0RB_1RB0LF_1LC0LE_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_0RE0LB_1LB0RF_1RC0RE_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_12 : ~halts (TM_from_str "1RB---_1RC0LB_1RD1LB_1LE1RE_1RG1LF_0LA0RG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD1RB_1RE1LE_1LG1RF_0RA0LG_1RF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RB_0LE0LB_1RE0RF_1RG0RB_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LB_0RE0RB_1LE0LF_1LG0LB_1RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_14 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_1LB0LE_0LB0RC_0RG0RA_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LF_1RB0RE_0RB0LC_0LG0LA_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_15 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1LE1RC_0LB1RA_1LB0LG_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LG_1RE1LC_0RB1LA_1RB0RG_0LE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_16 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LF_1RE1RA_1LC0RF_0LG0RB_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1RF_1LE1LA_1RC0LF_0RG0LB_1LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_17 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_18 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_1RE0LD_0LB0RF_1LD1LG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_1LE0RD_0RB0LF_1RD1RG_0LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_19 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RA_1RG0LE_1LD0LF_1RF1LE_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LA_1LG0RE_1RD0RF_1LF1RE_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1742_20 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RG_1RE1LD_1RA0LF_1RE0LE_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0RD1LG_1LE1RD_1LA0RF_1LE0RE_0LE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1742_21 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LG_0RB1RE_1LF1RA_1LC0LF_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB0RG_0LB1LE_1RF1LA_1RC0RF_0RA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_22 : ~halts (TM_from_str "1RB---_1RC0RD_1LC0LB_1LE0LE_1RF0LD_1RG0RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RC0RB_1RE0RE_1LF0RD_1LG0LE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1742_23 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0LG_1LE1RG_0LF0LE_1RF1LD_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0RG_1RE1LG_0RF0RE_1LF1RD_0LA0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1742_24 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RE_1LE0RA_1RC0LF_1LE0LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LE_1RE0LA_1LC0RF_1RE0RG_1RF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
