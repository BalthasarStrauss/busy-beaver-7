(* CTL7D_5201.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5201) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_00 : ~halts (TM_from_str "1RB0RD_1LC1RE_---1LD_1LE0RE_1LF1LA_0LG1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_---1RD_1RE0LE_1RF1RA_0RG1RF_1LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_01 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE1LD_0LB0RE_1RF1LB_1RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0RE1RD_0RB0LE_1LF1RB_1LA0RD_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_02 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LA1LD_1RA0LE_0LF0LG_---1LD_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RA1RD_1LA0RE_0RF0RG_---1RD_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_03 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_0LA0LE_1LG1RF_0RE0LA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LA_0RA0RE_1RG1LF_0LE0RA_0RD1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_04 : ~halts (TM_from_str "1RB0RD_1RC0LF_0RD0RB_1LE0RG_0LA1LB_1RA1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_0LD0LB_1RE0LG_0RA1RB_1LA1RE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_05 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD1RA_1LE1RA_0LB1LE_0LG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1LD1LA_1RE1LA_0RB1RE_0RG0RA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_06 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB1RG_1RE0LE_1LF1LE_1RB1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RB1LG_1LE0RE_1RF1RE_1LB1RD_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_07 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RC1LD_1LB1RA_1RD0RF_1LC0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RB_1LC1RD_1RB1LA_1LD0LF_1RC0LG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_08 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RC1LD_1LB1RA_1RD0RF_1LC1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RB_1LC1RD_1RB1LA_1LD0LF_1RC1LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_09 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LD1LC_1RE0LF_1LB0RD_1LG---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1RD1RC_1LE0RF_1RB0LD_1RG---_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_10 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA0RD_0RF1LB_1LF1RC_0LB0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA0LD_0LF1RB_1RF1LC_0RB0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5201_11 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD0LB_1LE0LC_1RF0RF_1LG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RD0RB_1RE0RC_1LF0LF_1RG0LA_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5201_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1RD_1RB1LE_0LD1LA_1RC1RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_---1LD_1LB1RE_0RD1RA_1LC1LG_1RD0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_13 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_1RF1RA_1LA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_1LF1LA_1RA1LG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_14 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_0LB0LA_1RF0RF_0LF0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LA0RD_0RB0RA_1LF0LF_0RF0LC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5201_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LC1LD_1LA1LF_0RE0RB_0LG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RC1RD_1RA1RF_0LE0LB_0RG0RF_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_16 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD1RB_1LE0RA_1LF0LE_0LG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_1LD1LB_1RE0LA_1RF0RE_0RG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_17 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD1LA_1LE1LD_0RF1RG_---1RA_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD1RA_1RE1RD_0LF1LG_---1LA_0RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_18 : ~halts (TM_from_str "1RB0RF_0LC0LG_0LE0RD_1RC0RG_1RA1LF_1LB---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RG_0RE0LD_1LC0LG_1LA1RF_1RB---_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_19 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LD1RC_1RA0LE_0LC0LG_1RA---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_1RD1LC_1LA0RE_0RC0RG_1LA---_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_20 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA0LE_1RE1LD_1RA1LB_0RG0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1RA0RE_1LE1RD_1LA1RB_0LG0LE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5201_21 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA0RD_1RG1RE_1LB1RC_1LF1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LA0LD_1LG1LE_1RB1LC_1RF1RB_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_22 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RF1LD_0LE0LC_1LB1LC_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LF1RD_0RE0RC_1RB1RC_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5201_23 : ~halts (TM_from_str "1RB0RF_1LC0LF_0LA1RD_---1RE_0RB1RC_1LG0LA_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0RA1LD_---1LE_0LB1LC_1RG0RA_1RB0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5201_24 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LD0LB_0RE1LB_1RA---_1RF1RE_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RD0RB_0LE1RB_1LA---_1LF1LE_0LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
