(* CTL7D_5507.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5507) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_00 : ~halts (TM_from_str "1RB0RC_0RC0LF_1RD1LE_1LA---_0LE1RA_1LF1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RF_1LD1RE_1RA---_0RE1LA_1RF1RG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_01 : ~halts (TM_from_str "1RB0RC_0RC0RA_0RD0RB_0RE0RG_1LF---_0LF0RA_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_0LD0LB_0LE0LG_1RF---_0RF0LA_1RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_02 : ~halts (TM_from_str "1RB0RC_0RC0RA_1RD0RD_1LE1LB_0LD1LF_0LF1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_1LD0LD_1RE1RB_0RD1RF_0RF1LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5507_03 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LD1RC_0RA1LE_0LF1LG_0LC---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_1RD1LC_0LA1RE_0RF1RG_0RC---_0RE0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_04 : ~halts (TM_from_str "1RB0RC_1LA0RD_---1RD_0RE1RE_1LF0RE_1LG0LA_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_---1LD_0LE1LE_1RF0LE_1RG0RA_0RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_05 : ~halts (TM_from_str "1RB0RC_1LB1RA_1LD1LF_0LE---_0RA0LC_0RA0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LA_1RD1RF_0RE---_0LA0RC_0LA0RG_1RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RE1LD_0LB1LG_0RA0LC_1RE1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0LE1RD_0RB1RG_0LA0RC_1LE1LF_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5507_07 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD1RE_1LB1LE_1RF0LC_0RC0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RB_1RD1LE_1RB1RE_1LF0RC_0LC0LG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_08 : ~halts (TM_from_str "1RB0RD_0LB1LC_0RA---_0RE1LF_0RF1RE_1LG0LF_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_0LA---_0LE1RF_0LF1LE_1RG0RF_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_09 : ~halts (TM_from_str "1RB0RD_0LC1RA_1LA1LD_0RE1LF_---1LF_0LG1LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_1RA1RD_0LE1RF_---1RF_0RG1RC_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_10 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD0RG_0LE0LF_0RA0LC_1LE1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD0LG_0RE0RF_0LA0RC_1RE1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_11 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RD_0RF0LG_0RB1LC_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LD_0LF0RG_0LB1RC_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_12 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RG_0RB0RF_1LF0RD_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LG_0LB0LF_1RF0LD_0LD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_13 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE1RG_0RB0RF_1LF0RA_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE1LG_0LB0LF_1RF0LA_1RF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5507_14 : ~halts (TM_from_str "1RB0RD_1LC0LA_1RA1LB_0LE1RE_1RF0RA_1RG---_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RA_1LA1RB_0RE1LE_1LF0LA_1LG---_1LB0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_15 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LC1RA_0RB0LE_0LF---_1LF0RG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RC1LA_0LB0RE_0RF---_1RF0LG_0LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_16 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_1LE0RE_0RB0RG_0RE---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_1RE0LE_0LB0LG_0LE---_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_17 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LG0LD_0RA0LE_0RG1LF_0LB1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RG0RD_0LA0RE_0LG1RF_0RB1LC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_18 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LC1RA_1LE0RE_0RB0RG_1LA---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RC1LA_1RE0LE_0LB0LG_1RA---_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_19 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA0RB_1LB0LE_1RF---_0RC0LD_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA0LB_1RB0RE_1LF---_0LC0RD_0RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_20 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD---_1RB1LE_1RA0LF_1LG1LF_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD---_1LB1RE_1LA0RF_1RG1RF_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_21 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LB1RF_1LE0LA_0LF---_0RB0LG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RB1LF_1RE0RA_0RF---_0LB0RG_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_22 : ~halts (TM_from_str "1RB0RD_1RC1RF_0RD1RF_1LE0LA_0LF---_0RB0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0LD1LF_1RE0RA_0RF---_0LB0RG_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_23 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1LB_0RA1LB_1RB---_0RG1LG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1RB_0LA1RB_1LB---_0LG1RG_0RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5507_24 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LA1LC_---1RE_0RF0LG_1LB0RC_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LD_1RA1RC_---1LE_0LF0RG_1RB0LC_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
