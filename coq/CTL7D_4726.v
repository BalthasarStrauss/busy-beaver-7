(* CTL7D_4726.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4726) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_00 : ~halts (TM_from_str "1RB---_0LC0LG_1LD0LD_1RE1LC_0RF1RG_1RC1RB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RD0RD_1LE1RC_0LF1LG_1LC1LB_1LA1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_01 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LC_0RE0LB_1RF0LC_0RA1RG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LD1RC_0LE0RB_1LF0RC_0LA1LG_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4726_02 : ~halts (TM_from_str "1RB---_0LC1RA_1LD0LC_0RE0LB_0RF1RD_1LB0RG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LA_1RD0RC_0LE0RB_0LF1LD_1RB0LG_1LC1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_03 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0LF_1LC1RE_1RD0LG_0LF1LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0LD0RF_1RC1LE_1LD0RG_0RF1RE_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_04 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RF_0LE0RD_1LF0RC_1RG0LD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LF_0RE0LD_1RF0LC_1LG0RD_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_05 : ~halts (TM_from_str "1RB---_0RC1LG_0RD1RC_1LE0LB_1LF1LD_1LB0LE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0LD1LC_1RE0RB_1RF1RD_1RB0RE_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_06 : ~halts (TM_from_str "1RB---_1LC0LD_1RF1LA_0LD1LE_1LC0LE_0RF0RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LF1RA_0RD1RE_1RC0RE_0LF0LG_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_07 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0RD_1LG1RE_0RF1RD_0LD0RA_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LE0LD_1RG1LE_0LF1LD_0RD0LA_0LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_08 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_1RE1LA_1LB1RE_0RG1RB_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_1LE1RA_1RB1LE_0LG1LB_1LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_09 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_10 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0LD_0LB0LC_1RF1LE_0RB1RF_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RE0RD_0RB0RC_1LF1RE_0LB1LF_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_11 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LD1LA_0RE0LC_0RF0RB_1RG1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RD1RA_0LE0RC_0LF0LB_1LG1LA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_12 : ~halts (TM_from_str "1RB0LC_0LC---_1LF0LD_0RE1LA_0RF1RE_1LG0RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RF0RD_0LE1RA_0LF1LE_1RG0LC_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_13 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD0LE_1LC---_1RF1LE_0RB1RF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD0RE_1RC---_1LF1RE_0LB1LF_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LF_0LB1RD_1LF0RD_0LG1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RF_0RB1LD_1RF0LD_0RG1RB_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_15 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD1LF_1RE---_1LC1RA_0RE0LG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD1RF_1LE---_1RC1LA_0LE0RG_1LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4726_16 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_0RG0LF_0RG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_0LG0RF_0LG---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4726_17 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1RA0LF_0RG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1LA0RF_0LG---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_18 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD0LB_1LE1RA_0RF1LD_---1RG_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RD0RB_1RE1LA_0LF1RD_---1LG_1LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_19 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1RE0LE_1RF1LA_0LG0RB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1LE0RE_1LF1RA_0RG0LB_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_20 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD---_0RE0LG_0RF1LE_1LF1LA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_0LD---_0LE0RG_0LF1RE_1RF1RA_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_21 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC1LD_1LE1LF_0RB1LE_---0RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC1RD_1RE1RF_0LB1RE_---0LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_22 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1LE_0LE0LF_0RA1LC_1LD0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1RE_0RE0RF_0LA1RC_1RD0RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_23 : ~halts (TM_from_str "1RB0LE_1LC1RE_---1LD_0RB1LD_0RF0LD_0RG1LF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_---1RD_0LB1RD_0LF0RD_0LG1RF_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4726_24 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD0LC_1RD0RA_1LC1LE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RD0RC_1LD0LA_1RC1RE_1LG1LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
