(* CTL7D_4535.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4535) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LB_1LA0LF_0RE1RF_1RC0RG_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD0RB_1RA0RF_0LE1LF_1LC0LG_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_01 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RG_1LD0LE_1LF---_0LA1LE_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD1LG_1RD0RE_1RF---_0RA1RE_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_02 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_1LD0LE_1LF1LC_0LA1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LG_1RD0RE_1RF1RC_0RA1RE_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_1LD0LE_1LF1LC_0LA1LE_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LG_1RD0RE_1RF1RC_0RA1RE_0LB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_04 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0RG_1LE1LF_0LE1RD_1LA0LF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_0LD0LG_1RE1RF_0RE1LD_1RA0RF_1RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_05 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LG_0LD0RE_1LF0LF_1LG0RB_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0RG_0RD0LE_1RF0RF_1RG0LB_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_06 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LE_0LD1RC_1LA0RF_1LG0LG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0RE_0RD1LC_1RA0LF_1RG0RG_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_07 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RE_1LA1LC_0RF0RE_0LB1RG_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1RD1LE_1RA1RC_0LF0LE_0RB1LG_0LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_08 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_1LA1RF_0RF0RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_1RA1LF_0LF0LG_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_09 : ~halts (TM_from_str "1RB---_1LC0LE_0LG1LD_1LE0LD_1LA1RF_0RF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RG1RD_1RE0RD_1RA1LF_0LF0LB_0RG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_10 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1RD_0RB0LD_1LD1RF_0RF0RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1LD_0LB0RD_1RD1LF_0LF0LG_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_11 : ~halts (TM_from_str "1RB---_1LC1LE_0LC1LD_1LA0LD_1RG1RF_1LG0RB_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RC1RD_1RA0RD_1LG1LF_1RG0LB_0LG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_12 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1LD_1LE0RB_0RB0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1RD_1RE0LB_0LB0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_0RB0RC_1LD0LC_1RB1RG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE0RD_0LB0LC_1RD0RC_1LB1LG_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_14 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_0LE0LC_1RF0RG_1RB0RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LB0RD_0RE0RC_1LF0LG_1LB0LG_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_15 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RE_0LE1LD_0RA1LF_1RG0RF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RD0LE_0RE1RD_0LA1RF_1LG0LF_1LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_16 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1LA1LE_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RC_1RA1RE_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_17 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0LA_1LE1LG_1RF0LD_1RA0RE_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD0RA_1RE1RG_1LF0RD_1LA0LE_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_18 : ~halts (TM_from_str "1RB0LA_1LC---_1LG0LD_1RE1LA_0RE1RF_1LF0LC_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1RG0RD_1LE1RA_0LE1LF_1RF0RC_0LF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4535_19 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LC0RD_1LF1LE_1LA0LF_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RC0LD_1RF1RE_1RA0RF_1LG---_0LG0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_20 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0LD_0RE---_1LF1LA_1RF0RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA0RD_0LE---_1RF1RA_1LF0LG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4535_21 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LE0LD_1RE0LG_0RF1LA_0RF1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RE0RD_1LE0RG_0LF1RA_0LF1LC_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4535_22 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LB_0LE1RE_0RE1RF_1RG---_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RB_0RE1LE_0LE1LF_1LG---_1RC0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4535_23 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LB_1RE1LG_1LB0RF_0RF0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RB_1LE1RG_1RB0LF_0LF0LD_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4535_24 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LB_1RE1RG_1LB0RF_0RF0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RB_1LE1LG_1RB0LF_0LF0LD_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
