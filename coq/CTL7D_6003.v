(* CTL7D_6003.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6003) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_00 : ~halts (TM_from_str "1RB1LE_1RC0LB_0RD---_0RE0RF_1LC1LA_1LF1RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_0LD---_0LE0LF_1RC1RA_1RF1LG_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RF_0LD1LA_1LB---_0LG0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LF_0RD1RA_1RB---_0RG0LG_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_02 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD1LC_1RE0RB_0LA1LF_0LE1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD1RC_1LE0LB_0RA1RF_0RE1RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_03 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LE1LD_1LB0LD_0RA---_0LG1LA_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_1RE1RD_1RB0RD_0LA---_0RG1RA_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_04 : ~halts (TM_from_str "1RB1LF_0LC1LD_1RD1LC_1LE0LB_1RF0RE_---1RG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RD_1LD1RC_1RE0RB_1LF0LE_---1LG_1LA0LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_05 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD0LB_1RE---_1LA1RG_0RG0LC_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD0RB_1LE---_1RA1LG_0LG0RC_1LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_06 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD1RF_1LE---_0RF1LD_1LG0LA_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_0RD1LF_1RE---_0LF1RD_1RG0RA_0RE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_07 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD1RE_1LA---_0LD0RG_0LF1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD1LE_1RA---_0RD0LG_0RF1LA_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_08 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD0RC_1RE---_1LA0RB_0LF1RA_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD0LC_1LE---_1RA0LB_0RF1LA_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_09 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0RF_0LE---_1LB0LE_1RG1RE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0LF_0RE---_1RB0RE_1LG1LE_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6003_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LB1LD_1LA0RE_1LB0RF_1RE0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RB1RD_1RA0LE_1RB0LF_1LE0RG_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0LC1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA0RF_0RC0LA_0RC1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_12 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LE0LD_0RB1LG_1LA0RE_1RD1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1RE0RD_0LB1RG_1RA0LE_1LD1LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_13 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RA0LD_0RD1RE_1LA0RF_0LG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1LA0RD_0LD1LE_1RA0LF_0RG0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_14 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD1RC_1RF0RE_0RF1RE_1LD1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD1LC_1LF0LE_0LF1LE_1RD1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_15 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD1RB_1LE1LD_0LA0RG_---0LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD1LB_1RE1RD_0RA0LG_---0RD_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_16 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1LE0LD_0RF0LA_1RD0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0LA_1RE0RD_0LF0RA_1LD0LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6003_17 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LC0RD_1LE0RA_1LF0LE_1RD1LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0RC0LD_1RE0LA_1RF0RE_1LD1RE_---1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_18 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LF1RD_1RE0RA_1LF0RC_0RE0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_0RF1LD_1LE0LA_1RF0LC_0LE0RB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_19 : ~halts (TM_from_str "1RB1LG_1LC---_0LD1LC_1LE0RF_0RD0LA_1RD1RF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_0RD1RC_1RE0LF_0LD0RA_1LD1LF_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_20 : ~halts (TM_from_str "1RB1LG_1LC0LA_1LE1LD_1LB1RF_1LF0RE_1RD0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1RE1RD_1RB1LF_1RF0LE_1LD0LE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_21 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RB0LD_0RD1LE_1RB0LA_1RE1RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LB0RD_0LD1RE_1LB0RA_1LE1LC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6003_22 : ~halts (TM_from_str "1RB1LG_1LC1LB_0RG0LD_0RE0LC_1RF---_1RA1RF_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_0LG0RD_0LE0RC_1LF---_1LA1LF_1LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_23 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1LE_0LE0RF_1LC0LE_1RE1RA_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1RE_0RE0LF_1RC0RE_1LE1LA_0LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6003_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RD_1LF0LE_1RC0LC_1LB1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD1LD_1RF0RE_1LC0RC_1RB1RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
