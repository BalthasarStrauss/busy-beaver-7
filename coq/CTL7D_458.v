(* CTL7D_458.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 458) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_00 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_---0LE_1LG1LF_1LA0LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_---0RE_1RG1RF_1RA0RC_0LB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_---0LE_1LG1LF_1LA0LC_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_---0RE_1RG1RF_1RA0RC_0LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_---0LE_1LG1LF_1LA0LC_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_---0RE_1RG1RF_1RA0RC_0LE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_---0LE_1LG1LF_1LA0LC_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_---0RE_1RG1RF_1RA0RC_1RA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_1RE1LD_0LF1LA_1RB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_1LE1RD_0RF1RA_1LB0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_1RF0LE_0LC1LF_1LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_1LF0RE_0RC1RF_1RA0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RC_0LB0LE_1LA0LD_0LG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LC_0RB0RE_1RA0RD_0RG0LD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RC_0LB0LE_1LA0LD_0LG1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LC_0RB0RE_1RA0RD_0RG1LC_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RC_0LB0LE_1LA0LD_1LG1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LC_0RB0RE_1RA0RD_1RG1LC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RF_0LB0LE_0RA0LD_1RG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LF_0RB0RE_0LA0RD_1LG0LA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RF_0LB0LE_1RD0LD_1RG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LF_0RB0RE_1LD0RD_1LG0LA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1LE_1LA0LC_1RA1RG_0RE1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1RE_1RA0RC_1LA1LG_0LE1RD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1LG_---0LE_1LA1LE_1RA0LD_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1RG_---0RE_1RA1RE_1LA0RD_0RB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RA_1LE0LD_1LA0LE_1LE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LA_1RE0RD_1RA0RE_1RE1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RE_0LA1LD_---1RB_1RA0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LE_0RA1RD_---1LB_1LA0RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RE_0LF1RC_0RD1RG_1LA0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LE_0RF1LC_0LD1LG_1RA0RA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RE_1LB0LD_1RA0RG_0RC0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LE_1RB0RD_1LA0LG_0LC0RC_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_17 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RE_1LB0LD_1RA0RG_0RC1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LE_1RB0RD_1LA0LG_0LC1LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_18 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RG_1LE0LD_1RF0LC_---0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LG_1RE0RD_1LF0RC_---0RG_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_19 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD---_1LE0RG_1RC1LF_1RA0LE_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD---_1RE0LG_1LC1RF_1LA0RE_0RC1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD---_1LE1RG_1RC1LF_1RA0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD---_1RE1LG_1LC1RF_1LA0RE_1RE0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_458_21 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LE_1RE0RE_1LA0RG_1LC1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RE_1LE0LE_1RA0LG_1RC1RC_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_458_22 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LE_1RE0RE_1LA1RG_1LC1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RE_1LE0LE_1RA1LG_1RC1RC_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_458_23 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LE_1RE0RE_1LA1RG_1LC1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RE_1LE0LE_1RA1LG_1RC1RC_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_458_24 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LE_1RE0RF_1LF0RG_1LA0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RE_1LE0LF_1RF0LG_1RA0RA_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
