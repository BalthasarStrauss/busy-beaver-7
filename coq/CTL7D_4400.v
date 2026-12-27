(* CTL7D_4400.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4400) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4400_00 : ~halts (TM_from_str "1RB---_0LC0RD_1LA1LC_0RD0RE_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1RA1RC_0LD0LE_1RF0RB_0RF1RG_1RB0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_01 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LC_1LA1LC_0RE0RF_1LG0LD_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD0RC_1RA1RC_0LE0LF_1RG0RD_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_02 : ~halts (TM_from_str "1RB---_0LC0RG_0RE0LD_1LB0RD_1LC1RF_1RG1RE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0LE0RD_1RB0LD_1RC1LF_1LG1LE_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_03 : ~halts (TM_from_str "1RB---_0LC0RG_1LA1RD_1LE0LC_0LE1LF_1LC0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RA1LD_1RE0RC_0RE1RF_1RC0RF_0LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_04 : ~halts (TM_from_str "1RB---_0LC1RE_0RF0LD_1LA0LD_1LE0RF_0RB1LG_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LF0RD_1RA0RD_1RE0LF_0LB1RG_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_05 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_0LD1LE_0LA0LE_1LG0RC_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_0RD1RE_0RA0RE_1RG0LC_0LG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_06 : ~halts (TM_from_str "1RB---_0RC1RD_0RD1RG_1LE0LG_0LF0LB_1RG0LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0LD1LG_1RE0RG_0RF0RB_1LG0RE_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4400_07 : ~halts (TM_from_str "1RB---_1LB0LC_1LA1RD_0RD0RE_1LF0LC_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1RA1LD_0LD0LE_1RF0RC_0RF1RG_1RC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_08 : ~halts (TM_from_str "1RB---_1LC0LD_1LA1LB_1LG1RE_0RE0RF_1LD0LC_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RA1RB_1RG1LE_0LE0LF_1RD0RC_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_09 : ~halts (TM_from_str "1RB---_1LC0LF_1LA0LD_1RE---_0RE0RB_0LD1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RA0RD_1LE---_0LE0LB_0RD1RG_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LA0RD_0RB0LD_1LD0RF_1LG0LC_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA0LD_0LB0RD_1RD0LF_1RG0RC_0RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_11 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1RD_1LA0RE_0RF0LC_1LG0LD_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD1LD_1RA0LE_0LF0RC_1RG0RD_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_12 : ~halts (TM_from_str "1RB---_1RC0LE_1LC0RD_0RA1LE_1RF0RE_1RB0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RC0LD_0LA1RE_1LF0LE_1LB0RG_0RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_13 : ~halts (TM_from_str "1RB---_1RC1RD_0LD0RA_1RB0LE_1LD0LF_0RG1RF_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0RD0LA_1LB0RE_1RD0RF_0LG1LF_1LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_14 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1RA_0LE0RF_1LD1LB_1LE1LC_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD1LA_0RE0LF_1RD1RB_1RE1RC_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4400_15 : ~halts (TM_from_str "1RB0LA_0LC1LC_0LD1LC_1RE---_0RE0RF_1LG0LC_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RC_0RD1RC_1LE---_0LE0LF_1RG0RC_0RG1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_16 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD0RC_1RE---_0RE0RF_1LG0LD_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD0LC_1LE---_0LE0LF_1RG0RD_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_17 : ~halts (TM_from_str "1RB0LA_1LC0LC_0RE1LD_1RE---_0RF0RB_1LG1LA_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_0LE1RD_1LE---_0LF0LB_1RG1RA_0RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4400_18 : ~halts (TM_from_str "1RB0LA_1LC0LD_0LG1LA_1LA0LE_1RF---_0RF0RB_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_0RG1RA_1RA0RE_1LF---_0LF0LB_0RG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_19 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LD0RD_1RB1LE_0LF1LA_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RD0LD_1LB1RE_0RF1RA_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_20 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LA1LD_1LC---_1RG0LF_1LF1LB_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RA1RD_1RC---_1LG0RF_1RF1RB_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_21 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LG0LD_1LA1LD_0RF1RF_1LC1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RG0RD_1RA1RD_0LF1LF_1RC1LB_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4400_22 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA---_0RD0RE_1LF0LC_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA---_0LD0LE_1RF0RC_0RF1RG_1RB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4400_23 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RE1LF_0RB0RE_1RD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1LE1RF_0LB0LE_1LD1RG_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4400_24 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1LG_1LF0RE_0LA0RC_0LE1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RD1RG_1RF0LE_0RA0LC_0RE1RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
