(* CTL7D_2063.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2063) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_00 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RF0LD_1LA0LG_---1LB_1LA0RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LF0RD_1RA0RG_---1RB_1RA0LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_01 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LE1LD_0LC0LA_0LF0RB_0RG1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_0RE1RD_0RC0RA_0RF0LB_0LG1LF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_02 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LA1RD_1LC1LB_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RA1LD_1RC1RB_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_03 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0LF_0LD0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0RF_0RD0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_04 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0RD_1RG1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0LD_1LG1LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_05 : ~halts (TM_from_str "1RB0RD_1LC1RE_1RF1RA_1RE0LE_0RB1LG_1RE1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1LF1LA_1LE0RE_0LB1RG_1LE1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_06 : ~halts (TM_from_str "1RB0RD_1RC---_0LA1LE_1LC1RE_1RF0LC_1RA1RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0RA1RE_1RC1LE_1LF0RC_1LA1LG_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_07 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD---_1LE1LD_1RF1RE_1RG1RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD---_1RE1RD_1LF1LE_1LG1LG_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_08 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD0LA_0RA1LE_0LC1LF_1LG---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_0RD0RA_0LA1RE_0RC1RF_1RG---_1RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_09 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LD0LG_1RA0LE_0LD0LF_1RF1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_1RD0RG_1LA0RE_0RD0RF_1LF1RE_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_10 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1RA_1RA0LE_1LD0LD_1RG---_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD1LA_1LA0RE_1RD0RD_1LG---_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_11 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RA_1RA0LE_1LF0LF_0LD0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LA_1LA0RE_1RF0RF_0RD0RC_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_12 : ~halts (TM_from_str "1RB0RD_1RC1LC_1LC0RD_1RA0LE_1LD0LF_1LG1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RC_1RC0LD_1LA0RE_1RD0RF_1RG1RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_13 : ~halts (TM_from_str "1RB0RD_1RC1LG_0LD0LG_1RF1LE_0RA1LC_1RA0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_0RD0RG_1LF1RE_0LA1RC_1LA0RE_---1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_14 : ~halts (TM_from_str "1RB0RD_1RC1RD_1RD---_1LE1RA_1RG0LF_1RE0LE_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1LD---_1RE1LA_1LG0RF_1LE0RE_0RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_15 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RF_0LE1LD_1LB1LE_1RB0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0LF_0RE1RD_1RB1RE_1LB0RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_16 : ~halts (TM_from_str "1RB0RE_0LC---_1LG1LD_1RA0LC_1RF0RD_0LF0RC_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1RG1RD_1LA0RC_1LF0LD_0RF0LC_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_17 : ~halts (TM_from_str "1RB0RE_0LC0LE_0RD1LC_---1LE_1RF0LF_1RG1LB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RE_0LD1RC_---1RE_1LF0RF_1LG1RB_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_18 : ~halts (TM_from_str "1RB0RE_0LC0RD_1LD1LB_1RA1RG_0RF---_1LA0LC_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LD_1RD1RB_1LA1LG_0LF---_1RA0RC_1RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2063_19 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RG_0RD0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LG_0LD0RA_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2063_20 : ~halts (TM_from_str "1RB0RE_0LC1LA_1RD1LC_---1RE_0LF1RA_1LG1LF_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RA_1LD1RC_---1LE_0RF1LA_1RG1RF_1LE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_21 : ~halts (TM_from_str "1RB0RE_0LC1RA_0RB1LD_1LA1LF_1LC0LG_1LA1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0LB1RD_1RA1RF_1RC0RG_1RA1RE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_22 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LA0LD_1LC0RG_0RF0LB_1LA1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1RA0RD_1RC0LG_0LF0RB_1RA1LD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_23 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RA1LD_1LE0LG_0LF1LE_0RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_1LA1RD_1RE0RG_0RF1RE_0LA0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2063_24 : ~halts (TM_from_str "1RB0RE_0LC1RF_---1LD_0LE0LG_1RF0LF_1RB0RA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_---1RD_0RE0RG_1LF0RF_1LB0LA_0LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
