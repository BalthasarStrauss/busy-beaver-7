(* CTL7D_1422.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1422) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_00 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1RA_1RF0LE_1LD0LD_0LC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD1LA_1LF0RE_1RD0RD_0RC0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_01 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD0RD_1LE1RA_0LC1LF_1LB0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_1LD0LD_1RE1LA_0RC1RF_1RB0RF_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1422_02 : ~halts (TM_from_str "1RB1RB_1RC1LD_1LA0RF_0LC1LE_1LB0RB_1RG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RD_1RA0LF_0RC1RE_1RB0LB_1LG1LE_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_03 : ~halts (TM_from_str "1RB1RB_1RC1LD_1LB0RF_0LG0LE_1RF0LA_0LB0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RD_1RB0LF_0RG0RE_1LF0RA_0RB0LE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_04 : ~halts (TM_from_str "1RB1RB_1RC1LE_0LD1RA_0RA1LD_0LB1RF_---0RG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RE_0RD1LA_0LA1RD_0RB1LF_---0LG_1RE0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_05 : ~halts (TM_from_str "1RB1RB_1RC1LE_0RD0LF_1RE0LD_0LF0RG_1LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RE_0LD0RF_1LE0RD_0RF0LG_1RD1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_06 : ~halts (TM_from_str "1RB1RB_1RC1LE_0RD1RF_1LE0LE_1LB1LC_1RG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RE_0LD1LF_1RE0RE_1RB1RC_1LG0LA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_07 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0LG_1RE1LD_1LB0RD_1LA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0RG_1LE1RD_1RB0LD_1RA0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_08 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0LG_1RE1LD_1LB0RD_1LF0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0RG_1LE1RD_1RB0LD_1RF0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1422_09 : ~halts (TM_from_str "1RB1RB_1RC1LF_1LD0RB_1LB0LE_0LC1LB_0RA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RF_1RD0LB_1RB0RE_0RC1RB_0LA0RG_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_10 : ~halts (TM_from_str "1RB1RB_1RC1LF_1RD0LC_0RE1RA_1LF1RG_1LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RF_1LD0RC_0LE1LA_1RF1LG_1RC1RF_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_11 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LC0LD_1LE0RB_1LF1RG_0RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RC0RD_1RE0LB_1RF1LG_0LA0RG_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_12 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD0RF_1LA0LE_---0LC_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD0LF_1RA0RE_---0RC_1LB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_13 : ~halts (TM_from_str "1RB1RB_1RC1RB_1RD0LF_0RE0LD_1RF1RG_1LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LB_1LD0RF_0LE0RD_1LF1LG_1RD1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_14 : ~halts (TM_from_str "1RB1RB_1RC1RD_0RD1RG_1RE1RA_1LF0LE_1LC0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LD_0LD1LG_1LE1LA_1RF0RE_1RC0LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_15 : ~halts (TM_from_str "1RB1RB_1RC1RD_0RD1RG_1RE1RA_1LF0LE_1LC1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LD_0LD1LG_1LE1LA_1RF0RE_1RC1RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_16 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LA---_1LE0RA_1RD0LF_1LG0LE_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LD_1RA---_1RE0LA_1LD0RF_1RG0RE_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_17 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LA---_1LE0RA_1RG0LF_1LG0LE_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LD_1RA---_1RE0LA_1LG0RF_1RG0RE_0RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_18 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LA---_1LE1RA_1RG0LF_1RE0LE_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LD_1RA---_1RE1LA_1LG0RF_1LE0RE_0RB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_19 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD1LB_1RA0LC_1LC0RF_0RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LE_1RD1RB_1LA0RC_1RC0LF_0LG1LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1422_20 : ~halts (TM_from_str "1RB1RB_1RC1RF_0RD0RA_1RE0LE_1LD0LF_1LC1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_0LD0LA_1LE0RE_1RD0RF_1RC1LG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1422_21 : ~halts (TM_from_str "1RB1RB_1RC1RF_0RD0RA_1RE0LE_1LD0LF_1LC1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_0LD0LA_1LE0RE_1RD0RF_1RC1LG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_22 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA0LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_23 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA0LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1422_24 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
