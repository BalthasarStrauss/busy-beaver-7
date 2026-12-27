(* CTL7D_3281.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3281) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_00 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LD0LD_0RA0LF_1LG1RC_1LB1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1RD0RD_0LA0RF_1RG1LC_1RB1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3281_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE1RD_1LB0LD_0RB1RF_0RG1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE1LD_1RB0RD_0LB1LF_0LG1LC_1RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_02 : ~halts (TM_from_str "1RB1RA_1LC0RD_---0LD_1RA1LE_0LF0LB_1LA1LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_---0RD_1LA1RE_0RF0RB_1RA1RG_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RG0LD_1LA0LC_1RF0RG_1RA0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LG0RD_1RA0RC_1LF0LG_1LA0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1RA0LC_0RF1RG_1LG0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1LA0RC_0LF1LG_1RG0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_05 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RA0LD_1RC0LE_0RF0LC_1RE0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LA0RD_1LC0RE_0LF0RC_1LE0LG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_06 : ~halts (TM_from_str "1RB1RA_1LC1RD_---1LD_0RA1LE_---0LF_1LD1LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_---1RD_0LA1RE_---0RF_1RD1RG_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_07 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RF_1LE0RG_1LB0LB_1RC---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD0LF_1RE0LG_1RB0RB_1LC---_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_08 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RA_1RF0LE_1LB1LE_0LC1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_1RD1LA_1LF0RE_1RB1RE_0RC1LG_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_09 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB0RE_0LA0LB_1LF1RF_1RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB0LE_0RA0RB_1RF1LF_1LG1LC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_10 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB0RF_0RE0LB_---1LF_0LA1RG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB0LF_0LE0RB_---1RF_0RA1LG_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3281_11 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1LE_0RF1LC_1LD0LC_---1RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD1RE_0LF1RC_1RD0RC_---1LG_0LF1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_12 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD0RD_1LE0LF_1RA1LD_1RG1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LF_1RD0LD_1RE0RF_1LA1RD_1LG1RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_13 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LA---_1LE0RA_1RG0LF_1LG0LE_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LD_1RA---_1RE0LA_1LG0RF_1RG0RE_0RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_14 : ~halts (TM_from_str "1RB1RB_1LA0RC_1RD0LD_1RE1LG_1LF0LB_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA0LC_1LD0RD_1LE1RG_1RF0RB_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_15 : ~halts (TM_from_str "1RB1RB_1LC0LC_1RD1LB_1LA1RE_0RG1RF_0RD1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RC_1LD1RB_1RA1LE_0LG1LF_0LD1LF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_16 : ~halts (TM_from_str "1RB1RB_1LC1RA_1LA0RD_1LE1RD_0LC1LF_1LD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LA_1RA0LD_1RE1LD_0RC1RF_1RD1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_17 : ~halts (TM_from_str "1RB1RB_1LC1RD_1LE0RB_1RC0RG_1RG1LF_---1LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LD_1RE0LB_1LC0LG_1LG1RF_---1RE_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_18 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RG_0LE0RE_1LF1LE_0RC0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LG_0RE0LE_1RF1RE_0LC0RF_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_19 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD---_1RE1RD_1LF0RA_0RB0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LE_1RD---_1LE1LD_1RF0LA_0LB0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_20 : ~halts (TM_from_str "1RB1RC_0LC1LE_1RD0RD_1LB1RF_1RC0LB_0RG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RE_1LD0LD_1RB1LF_1LC0RB_0LG0LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_21 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LF_1RE0LE_1LF1RA_1RG1LC_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0LD0RF_1LE0RE_1RF1LA_1LG1RC_0RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_22 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RF_1LE1LG_0LA0LA_1LF1RA_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LF_1RE1RG_0RA0RA_1RF1LA_0RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3281_23 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RG_0LE0LG_1RF1LD_0LC---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD0LG_0RE0RG_1LF1RD_0RC---_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3281_24 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD1LG_1LE0RA_1LF0LE_1RD0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LD_0RD1RG_1RE0LA_1RF0RE_1LD0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
