(* CTL7D_1729.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1729) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_00 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LD1LD_1LE0LC_1LF0RG_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0RD1RD_1RE0RC_1RF0LG_0LG---_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_01 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LE0RA_0LD1RC_1RF1LB_---1LA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RE0LA_0RD1LC_1LF1RB_---1RA_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_02 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LE0RA_0LD1RC_1RF1LB_---1RC_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RE0LA_0RD1LC_1LF1RB_---1LC_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_03 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA1RA_1LE0RC_1RA0LF_0RB0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA1LA_1RE0LC_1LA0RF_0LB0RE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LG0RD_1RA1LE_0LF0LB_1LD1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RG0LD_1LA1RE_0RF0RB_1RD1LB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1729_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RA1LD_1RE0LB_---1LF_0LC1LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0LA1RD_1LE0RB_---1RF_0RC1RG_1RF1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_06 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LG0RD_1RA1LE_0LF0LB_1LD1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RG0LD_1LA1RE_0RF0RB_1RD1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_07 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LD_0RC1RE_0LF---_0LG0LF_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LA0RD_0LC1LE_0RF---_0RG0RF_1LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_08 : ~halts (TM_from_str "1RB1RD_1LC0RD_0RA0LD_1LB0RE_0LF1RF_1LG---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0LA0RD_1RB0LE_0RF1LF_1RG---_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_09 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LA0RA_0LE1RC_0LB1LD_1LE0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RA0LA_0RE1LC_0RB1RD_1RE0LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_10 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LE1RA_1RC---_1RG0LF_1RE0LE_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RE1LA_1LC---_1LG0RF_1LE0RE_1RE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_11 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LB0RE_0RF1RA_---1LG_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RB0LE_0LF1LA_---1RG_0LG1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_12 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LD0RE_1RF1RA_---1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RD0LE_1LF1LA_---1RG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_13 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RE0LF_1RG0RA_1RB1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LE0RF_1LG0LA_1LB1RC_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_14 : ~halts (TM_from_str "1RB1RD_1LC1LC_1LD0LB_1RE0LC_1RA1RF_0RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RC_1RD0RB_1LE0RC_1LA1LF_0LD1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_15 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RD0LC_1LE0RB_---0LF_0LB0LG_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LD0RC_1RE0LB_---0RF_0RB0RG_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1729_16 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LF1LD_0RE0RA_1LE0LC_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RF1RD_0LE0LA_1RE0RC_0LA0RG_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1729_17 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LF1LD_0RE0RA_1LG0LC_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RF1RD_0LE0LA_1RG0RC_0LA0RG_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_18 : ~halts (TM_from_str "1RB1RD_1LC1RE_0LD1LB_0LE0RA_1LA0LF_1LG1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_0RD1RB_0RE0LA_1RA0RF_1RG1RC_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_19 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LD_0LC0LF_0RG0RD_1LD1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RD_0RC0RF_0LG0LD_1RD1RC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_20 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LF1LD_0RE0LC_0RG0LB_1RB0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RF1RD_0LE0RC_0LG0RB_1LB0LA_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_21 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RF_1RE1LD_1RA0LE_0RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB0LF_1LE1RD_1LA0RE_0LG1LC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_22 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0LE_1LC1RF_1LG1RF_0RA---_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0RE_1RC1LF_1RG1LF_0LA---_0LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_23 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RD_1RE1LC_0RA0LF_0LG1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LD_1LE1RC_0LA0RF_0RG1RB_---1LB") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1729_24 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LA---_1RE1RA_0LF1LE_0RA1LG_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_0RA---_1LE1LA_0RF1RE_0LA1RG_0RF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
