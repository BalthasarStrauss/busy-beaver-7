(* CTL7D_6795.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6795) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_00 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LA_0RE1LB_1RF0RG_1RG0RC_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1RA_0LE1RB_1LF0LG_1LG0LC_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_01 : ~halts (TM_from_str "1RB---_1LC0LC_0RG1LD_0LE0LD_0RF1RG_1RF0RB_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0LG1RD_0RE0RD_0LF1LG_1LF0LB_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_02 : ~halts (TM_from_str "1RB---_1LC0LC_0RG1LD_0LE0LD_0RF1RG_1RF1LE_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0LG1RD_0RE0RD_0LF1LG_1LF1RE_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6795_03 : ~halts (TM_from_str "1RB---_1LC0LD_1LD0LC_1RE1LG_1RC0RF_0RF0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RD0RC_1LE1RG_1LC0LF_0LF0RD_1LA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6795_04 : ~halts (TM_from_str "1RB---_1LC0LD_1LD0LC_1RE1LG_1RF0RE_0LE1RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RD0RC_1LE1RG_1LF0LE_0RE1LC_1LA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_05 : ~halts (TM_from_str "1RB---_1LC0LE_1RF0LD_1LE1LG_0LB0LG_0RF1RA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LF0RD_1RE1RG_0RB0RG_0LF1LA_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_06 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE0RD_1RA0RF_1RE0LG_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_0LE0LD_1LA0LF_1LE0RG_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6795_07 : ~halts (TM_from_str "1RB---_1LC0RC_1LD0LC_1RE0LC_1RB0RF_0LG0RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RD0RC_1LE0RC_1LB0LF_0RG0LG_0LE0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_08 : ~halts (TM_from_str "1RB---_1LC0RD_0RB1RD_0LC0RE_1LF1LA_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LB1LD_0RC0LE_1RF1RA_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_09 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LB_0RE1RF_0LD0RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RB_0LE1LF_0RD0LG_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_0RA1LG_1RF0LC_1RB0LF_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_0LA1RG_1LF0RC_1LB0RF_0RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_0RE0LA_0LE1RF_1RG0RD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_0LE0RA_0RE1LF_1LG0LD_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6795_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_1LE0RB_0LB1LD_1RG0RF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LF0RD_1RE0LB_0RB1RD_1LG0LF_0LA1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_13 : ~halts (TM_from_str "1RB---_1LC1LG_0LC1RD_1LG0RE_1LF0LF_0RF0RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RC1LD_1RG0LE_1RF0RF_0LF0LB_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_14 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_0LE1LF_1RG0LF_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_0RE1RF_1LG0RF_1RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_15 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_0LF0LF_0RC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_0RF0RF_0LC1RG_0RA0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_16 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_0LF0RE_0RC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_0RF0LE_0LC1RG_0RA0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_17 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_1LA0LF_1RC1LG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_1RA0RF_1LC1RG_1RE0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_18 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_1LG0RF_0LF0RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_1RG0LF_0RF0LC_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_19 : ~halts (TM_from_str "1RB---_1LC1RE_0LC1LD_1RB0RF_0RE0RB_1LG0LF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RC1RD_1LB0LF_0LE0LB_1RG0RF_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6795_20 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LD_1LA0LF_1LE0RB_1RC1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RD_1RA0RF_1RE0LB_1LC1RG_1RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_21 : ~halts (TM_from_str "1RB---_1LC1RE_0RE1LD_1LA0LD_0LF0RB_0LC0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LE1RD_1RA0RD_0RF0LB_0RC0LG_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_22 : ~halts (TM_from_str "1RB---_1LC1RE_0RE1RD_1LA0LD_1LF0RB_0LF0LG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LE1LD_1RA0RD_1RF0LB_0RF0RG_1LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_23 : ~halts (TM_from_str "1RB---_1LC1RF_0LC0LD_0RE1LG_1LA---_0RF0RB_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RC0RD_0LE1RG_1RA---_0LF0LB_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6795_24 : ~halts (TM_from_str "1RB---_1LC1RF_0LC0LD_0RE1LG_1LA1LE_0RF0RB_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RC0RD_0LE1RG_1RA1RE_0LF0LB_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
