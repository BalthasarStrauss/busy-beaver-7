(* CTL7D_6060.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6060) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_00 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LE_1LE1RB_0RG0LF_1LE0LE_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RE_1RE1LB_0LG0RF_1RE0RE_0RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_01 : ~halts (TM_from_str "1RB---_0RC1RD_0RD1RA_1LE0RD_1LF1LB_0LE1RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0LD1LA_1RE0LD_1RF1RB_0RE1LG_0LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_02 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0RB_1LE0LC_1LD0LF_0RD0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0LB_1RE0RC_1RD0RF_0LD0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6060_03 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0LE_1LC1RE_0RA0LF_0LG1RF_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1LD0RE_1RC1LE_0LA0RF_0RG1LF_0LB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_04 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1LF_0LD1RA_1LF---_1LE1LG_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1RF_0RD1LA_1RF---_1RE1RG_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_05 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RA_1LE0RF_0RB0LC_1RG1RD_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LA_1RE0LF_0LB0RC_1LG1LD_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6060_06 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LA_0LE0LG_1LB1LC_1LE0RB_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RA_0RE0RG_1RB1RC_1RE0LB_1RF0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6060_07 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LE_0LE1RB_0RF0LC_0RG1RD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RE_0RE1LB_0LF0RC_0LG1LD_0RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_08 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LE_1LE0RA_1LG0RF_0LG1RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RE_1RE0LA_1RG0LF_0RG1LE_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_09 : ~halts (TM_from_str "1RB---_1LB1RC_0RF0RD_0RE1LE_0LB0RC_0LG0RD_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LF0LD_0LE1RE_0RB0LC_0RG0LD_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_10 : ~halts (TM_from_str "1RB---_1LC0LF_0RD1LB_1LC0RE_0RA1RE_1RA0LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LD1RB_1RC0LE_0LA1LE_1LA0RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_11 : ~halts (TM_from_str "1RB---_1LC0RA_1LE0LD_0LE0LC_0RF1LD_0RG1RF_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RE0RD_0RE0RC_0LF1RD_0LG1LF_0RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6060_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LE0LD_1LA1RF_1LF1LE_0RD1LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RE0RD_1RA1LF_1RF1RE_0LD1RG_0RF0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_13 : ~halts (TM_from_str "1RB---_1LC0RB_1LF0LD_1LE0RA_1RD0RG_0LC1LG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RF0RD_1RE0LA_1LD0LG_0RC1RG_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RE1LD_0RB0RE_1RB0LF_0LG1LA_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LE1RD_0LB0LE_1LB0RF_0RG1RA_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_15 : ~halts (TM_from_str "1RB---_1LC0RD_0LC1RB_0RE0RB_1LE0RF_1LB0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RC1LB_0LE0LB_1RE0LF_1RB0LG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_16 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1RD_1LA0RD_1LE1LF_1LG1RF_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1LD_1RA0LD_1RE1RF_1RG1LF_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_17 : ~halts (TM_from_str "1RB---_1LC0RF_0RD0LD_1LE0RE_1LF0LG_1RB1LA_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LD0RD_1RE0LE_1RF0RG_1LB1RA_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_18 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LB0LG_0LD0RF_0RA1RD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RB0RG_0RD0LF_0LA1LD_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_19 : ~halts (TM_from_str "1RB---_1LC1LE_0LB1LD_1RD0RE_1RG0LF_0RE0LA_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RB1RD_1LD0LE_1LG0RF_0LE0RA_1RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_20 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LD_1LA0LC_1RF0RE_0LB1RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RD_1RA0RC_1LF0LE_0RB1LG_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_21 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1LD_1LB0LD_0RF0RF_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RA1RD_1RB0RD_0LF0LF_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_22 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_1RA0LC_0RF1RE_1LB0RG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_1LA0RC_0LF1LE_1RB0LG_0RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_23 : ~halts (TM_from_str "1RB---_1LC1RB_0LF0RD_1RA1RE_0RB0RA_0LG0LC_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RF0LD_1LA1LE_0LB0LA_0RG0RC_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6060_24 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_0RE1LE_1LB1LE_0RG0LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_0LE1RE_1RB1RE_0LG0RC_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
