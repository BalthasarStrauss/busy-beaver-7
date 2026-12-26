(* CTL7D_1374.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1374) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1374_00 : ~halts (TM_from_str "1RB1RB_0RC0LD_1RD1RB_1LE0LG_0RE0LF_1LB---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_1LD1LB_1RE0RG_0LE0RF_1RB---_1LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1374_01 : ~halts (TM_from_str "1RB1RB_0RC0LD_1RD1RB_1LE0LG_1LG0LF_1LB---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_1LD1LB_1RE0RG_1RG0RF_1RB---_1LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1374_02 : ~halts (TM_from_str "1RB1RB_0RC0LD_1RD1RB_1LE0LG_1RG0LF_1LB---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_1LD1LB_1RE0RG_1LG0RF_1RB---_1LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_03 : ~halts (TM_from_str "1RB1RB_0RC0LE_0RD1RC_1LA1RA_---1LF_0LG1LF_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RE_0LD1LC_1RA1LA_---1RF_0RG1RF_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_04 : ~halts (TM_from_str "1RB1RB_0RC0LG_0RD1RC_1RE1RA_1LF---_1LB1LF_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RG_0LD1LC_1LE1LA_1RF---_1RB1RF_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_05 : ~halts (TM_from_str "1RB1RB_0RC0RD_1LA1RE_1LE1RA_0LF---_1RA0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LD_1RA1LE_1RE1LA_0RF---_1LA0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_06 : ~halts (TM_from_str "1RB1RB_0RC0RD_1LD1RG_0LE---_0RA1LF_1RG0LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LD_1RD1LG_0RE---_0LA1RF_1LG0RG_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_07 : ~halts (TM_from_str "1RB1RB_0RC0RE_1LD1RC_1LE1LF_---0LF_1LB0RG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LE_1RD1LC_1RE1RF_---0RF_1RB0LG_1RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_08 : ~halts (TM_from_str "1RB1RB_0RC0RE_1LD1RF_1RB0LG_1LF1RA_0LG---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LE_1RD1LF_1LB0RG_1RF1LA_0RG---_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_09 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD1LE_0LE1LG_1RA0LB_1LC0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LF_1RD1RE_0RE1RG_1LA0RB_1RC0LC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_10 : ~halts (TM_from_str "1RB1RB_0RC0RG_1LD0LF_1LE---_1LF1LE_1RA0LC_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LG_1RD0RF_1RE---_1RF1RE_1LA0RC_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_11 : ~halts (TM_from_str "1RB1RB_0RC0RG_1LD0LF_1RE---_1LF1LE_1RA0LC_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LG_1RD0RF_1LE---_1RF1RE_1LA0RC_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_12 : ~halts (TM_from_str "1RB1RB_0RC0RG_1LD0RF_1LE---_1LA0LF_0LE0LA_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LG_1RD0LF_1RE---_1RA0RF_0RE0RA_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_13 : ~halts (TM_from_str "1RB1RB_0RC0RG_1LD1LF_0LE0LC_1LG0LF_1LC---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LG_1RD1RF_0RE0RC_1RG0RF_1RC---_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_14 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1LE0LC_1RA0LD_1RG1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LG_1LD0RF_1RE0RC_1LA0RD_1LG1RC_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_15 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0RF_1RE0LF_1LD1RB_1LD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LG_1LD0LF_1LE0RF_1RD1LB_1RD0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_16 : ~halts (TM_from_str "1RB1RB_0RC1LB_1LD1RF_1LE0LE_1RB0LD_---1RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RB_1RD1LF_1RE0RE_1LB0RD_---1LG_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_17 : ~halts (TM_from_str "1RB1RB_0RC1LF_0RD1RC_0RE1RA_1LA1LG_---1LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RF_0LD1LC_0LE1LA_1RA1RG_---1RG_1RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_18 : ~halts (TM_from_str "1RB1RB_0RC1LF_0RD1RC_1RE1RA_1LA1LG_---1LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RF_0LD1LC_1LE1LA_1RA1RG_---1RG_1RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_19 : ~halts (TM_from_str "1RB1RB_0RC1LG_1RD1LC_1LE0RE_1RF0LC_---0RB_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RG_1LD1RC_1RE0LE_1LF0RC_---0LB_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_20 : ~halts (TM_from_str "1RB1RB_0RC1RA_1RD0LC_1RE0LG_1LF0RF_---1LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LA_1LD0RC_1LE0RG_1RF0LF_---1RG_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_21 : ~halts (TM_from_str "1RB1RB_0RC1RC_0LD1RG_1RE---_1LF0LE_1LG0LE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LC_0RD1LG_1LE---_1RF0RE_1RG0RE_0RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_22 : ~halts (TM_from_str "1RB1RB_0RC1RC_1LD1RG_0LE---_1LF0LE_1LG0LE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LC_1RD1LG_0RE---_1RF0RE_1RG0RE_0RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1374_23 : ~halts (TM_from_str "1RB1RB_0RC1RE_1RD1RG_1LE0LD_1LA0RF_1RA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LE_1LD1LG_1RE0RD_1RA0LF_1LA1RG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1374_24 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD0RG_1LE0LE_1RB0LD_0LF0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD0LG_1RE0RE_1LB0RD_0RF0LA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
