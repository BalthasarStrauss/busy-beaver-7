(* CTL7D_6532.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6532) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LG_1LB0RA_0RB0RD_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RG_1RB0LA_0LB0LD_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LG_1LB0RA_0RG0RD_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RG_1RB0LA_0LG0LD_0RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_02 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LG_1LG0RA_0RB0RD_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RG_1RG0LA_0LB0LD_0RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_03 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC1RG_0RF0LD_1LB0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RE1RD_0RC1LG_0LF0RD_1RB0LA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_04 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC1RG_0RF0LD_1LD0RA_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RE1RD_0RC1LG_0LF0RD_1RD0LA_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_05 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_0LE1RF_0LB1LE_1RB0RG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_0RE1LF_0RB1RE_1LB0LG_0LA0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_06 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LG_1LE1LF_1RD0LD_0RE0RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RG_1RE1RF_1LD0RD_0LE0LG_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LG_0RE0RG_1RF0LF_1LE1LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RG_0LE0LG_1LF0RF_1RE1RD_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_08 : ~halts (TM_from_str "1RB---_1LC0RD_0RD0LC_1LE1RF_1LB1RG_0RG1RB_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LD0RC_1RE1LF_1RB1LG_0LG1LB_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6532_09 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1LD_1LB0LD_1RG1LB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LF_1RE1RD_1RB0RD_1LG1RB_0LA1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_10 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0LF_1RE0LB_0LF1RB_0LC1LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0RF_1LE0RB_0RF1LB_0RC1RF_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_11 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RG_1RE0LD_0RF0RC_0LC1RA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LG_1LE0RD_0LF0LC_0RC1LA_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_12 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LG_0LE1LE_1LB0LE_0RG0LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0RG_0RE1RE_1RB0RE_0LG0RD_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_13 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_0RA1LE_0LD0LC_1LC0RA_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_0LA1RE_0RD0RC_1RC0LA_0LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6532_14 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RA_1LE0LE_0RB0LF_1LG1LE_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD1LA_1RE0RE_0LB0RF_1RG1RE_0LC0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_15 : ~halts (TM_from_str "1RB0LB_1LC1RD_---1RA_0LE0LA_1LG0RF_1LD0RE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_---1LA_0RE0RA_1RG0LF_1RD0LE_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6532_16 : ~halts (TM_from_str "1RB0LB_1RC1LD_1RD---_0LA0LE_1LF0RG_1RG0LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1LD---_0RA0RE_1RF0LG_1LG0RF_1RA0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6532_17 : ~halts (TM_from_str "1RB0LC_0LC0LE_---1RD_0RE0LG_1RF1RA_1LG0RC_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RE_---1LD_0LE0RG_1LF1LA_1RG0LC_1RD1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_18 : ~halts (TM_from_str "1RB0LC_1LA0LF_0RD0RG_1RE---_0RB1RC_1RD1RB_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_0LD0LG_1LE---_0LB1LC_1LD1LB_0RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_19 : ~halts (TM_from_str "1RB0LC_1LC---_1LD1LC_0RE1RA_1RG0RF_1RA1RE_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RD1RC_0LE1LA_1LG0LF_1LA1LE_1RF1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6532_20 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LC_0RA1RE_1RG0RF_1LB1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RC_0LA1LE_1LG0LF_1RB1RD_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_21 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_1LA0LD_0LF0RB_1RG---_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LE0RD_1RA0RD_0RF0LB_1LG---_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_22 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RD1LB_0RE1LE_1RA0RA_1LG0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_1LD1RB_0LE1RE_1LA0LA_1RG0LD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_23 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LA0RD_1LC0LE_1RF---_1RG1RB_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LC_0RA0LD_1RC0RE_1LF---_1LG1LB_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6532_24 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1LC_0RE1RA_1RG0RF_1RA1RE_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1RC_0LE1LA_1LG0LF_1LA1LE_0LF0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
