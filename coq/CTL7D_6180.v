(* CTL7D_6180.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6180) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_00 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1RD_1LE1RD_0LA1LF_0RD0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_0LF1LD_1RE1LD_0RA1RF_0LD0RG_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LG1LD_0LE1LA_0RA1RC_1LC0RF_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RG1RD_0RE1RA_0LA1LC_1RC0LF_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_02 : ~halts (TM_from_str "1RB---_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG0LB_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG0RB_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_03 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1LD_1LE1LB_1LG1LF_0LF1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1RD_1RE1RB_1RG1RF_0RF1LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_04 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1LA_1LE1LB_0LE1RA_1LG0RB_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD1RA_1RE1RB_0RE1LA_1RG0LB_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_05 : ~halts (TM_from_str "1RB---_0RC0RF_1LC0RD_0LE0RE_1LE1LA_1LG0RB_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RC0LD_0RE0LE_1RE1RA_1RG0LB_0RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_06 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RC_1LB1RC_1LF0RC_0LG0LA_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LC_1RB1LC_1RF0LC_0RG0RA_0RE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_07 : ~halts (TM_from_str "1RB---_1LB0LC_1RC0LD_1LA1RE_1RF0LB_1LC0RG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LC0RD_1RA1LE_1LF0RB_1RC0LG_0LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_08 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0RC_1LB0LF_1LF0LF_1LG1RA_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LD0LC_1RB0RF_1RF0RF_1RG1LA_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_09 : ~halts (TM_from_str "1RB---_1LC1LC_0RE1LD_1LB1LG_0RF1RE_1LA0LC_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_0LE1RD_1RB1RG_0LF1LE_1RA0RC_0RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_10 : ~halts (TM_from_str "1RB---_1LC1RD_1LA1LD_1RB1LE_0LF0RB_0LG0RB_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RA1RD_1LB1RE_0RF0LB_0RG0LB_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LB1LD_0LE1LA_0RA1RF_1LG0RF_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RB1RD_0RE1RA_0LA1LF_1RG0LF_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_12 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0RF0LE_0RD0LD_1RB0LG_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_0LF0RE_0LD0RD_1LB0RG_1LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_13 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_1RB0LE_1LB1LF_1LA0RG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LC_1LB0RE_1RB1RF_1RA0LG_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_14 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RE_0LE---_1LE0RB_1LG0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD0LE_0RE---_1RE0LB_1RG0LC_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1LB0LE_1RF0LD_0RA0LF_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1RB0RE_1LF0RD_0LA0RF_0LE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_16 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0RF_1LE0RC_0RG0LF_1LB1LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1LD0LF_1RE0LC_0LG0RF_1RB1RG_0RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6180_17 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD1RC_1LE0LG_1LF---_1LA1LG_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD1LC_1RE0RG_1RF---_1RA1RG_0LC1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LD1LB_1LE1RD_1LF1RG_1LA---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0RD1RB_1RE1LD_1RF1LG_1RA---_1LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF0LD_1LA0RE_1RC---_1LA1RG_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LF0RD_1RA0LE_1LC---_1RA1LG_1LC1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_20 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LG0LD_1LA1LE_1RF---_0RB0RE_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RG0RD_1RA1RE_1LF---_0LB0LE_0LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_21 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RF_0LE0LD_0RB1LF_1RC0RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_1RD1LF_0RE0RD_0LB1RF_1LC0LG_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_22 : ~halts (TM_from_str "1RB0LB_1RC1LA_0LD1RF_0RE1LD_1LE1LB_0RG1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_0RD1LF_0LE1RD_1RE1RB_0LG1LE_---0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_23 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LE_1LE0LF_0RB0LF_1LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RE_1RE0RF_0LB0RF_1RA0RG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6180_24 : ~halts (TM_from_str "1RB0LC_0RC1LE_0LD0RG_1LB0LF_0RD1RC_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_0RD0LG_1RB0RF_0LD1LC_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
