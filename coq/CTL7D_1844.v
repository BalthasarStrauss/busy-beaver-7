(* CTL7D_1844.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1844) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0RE0LE_0RG0LB_1RB1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_0LE0RE_0LG0RB_1LB1LD_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0RE0LE_1RB0LB_0RG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_0LE0RE_1LB0RB_0LG1LD_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0RE0LE_1RB0LB_1RB1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_0LE0RE_1LB0RB_1LB1LG_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1844_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1RD_1LF1LE_---0LD_1LG0LB_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1LD_1RF1RE_---0RD_1RG0RB_1RC1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1LE0LF_1RB0LB_0LB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1RE0RF_1LB0RB_0RB1LG_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_0LE0RC_1LF0LF_0RB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_0RE0LC_1RF0RF_0LB0RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_0LE0RC_1LF1LC_0RB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_0RE0LC_1RF1RC_0LB0RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0LE0LC_1LA1RB_0RG0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0RE0RC_1RA1LB_0LG0RB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0LE0LC_1LA1RB_0RG0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0RE0RC_1RA1LB_0LG0RB_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0LE0LC_1LA1RF_0RG0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0RE0RC_1RA1LF_0LG0RB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0LE0LC_1LF0LG_1RB0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0RE0RC_1RF0RG_1LB0LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0LE0LC_1LF1LG_1RB0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0RE0RC_1RF1RG_1LB0LD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0LE0LG_0RA1LB_1RB0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0RE0RG_0LA1RB_1LB0RB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0LE0LG_1LF0LA_1RB0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0RE0RG_1RF0RA_1LB0LD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1844_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0LE0RC_1RE0LB_0RG0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0RE0LC_1LE0RB_0LG0LB_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1844_15 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0LE0RC_1RE0LB_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0RE0LC_1LE0RB_1LG0LB_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_16 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LB0LB_1LA1LG_1RA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0RB0RB_1RA1RG_1LA0LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_17 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_1LB1LD_1RB---_0RG1RB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_1RB1RD_1LB---_0LG1LB_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_18 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_1LB1LD_1RB0LG_0RB1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_1RB1RD_1LB0RG_0LB1LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_19 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_1LB1LD_1RB1LG_0RB1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_1RB1RD_1LB1RG_0LB1LB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_20 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_1LB1LD_1RB1LG_0RB1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_1RB1RD_1LB1RG_0LB1LB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1844_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE1LD_0LC1LF_1RB0LG_0LB0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE1RD_0RC1RF_1LB0RG_0RB0LB_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_22 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE1LD_0LC1RB_1RD0RF_0RG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE1RD_0RC1LB_1LD0LF_0LG0RB_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_23 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE1LD_0LC1RB_1RD0RF_1RG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE1RD_0RC1LB_1LD0LF_1LG0RB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1844_24 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE1LD_0LC1RB_1RD0RG_1RG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE1RD_0RC1LB_1LD0LG_1LG0RB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
