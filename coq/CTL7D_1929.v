(* CTL7D_1929.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1929) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1929_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LG_---1LE_0LF0LC_1RA1LD_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1RG_---1RE_0RF0RC_1LA1RD_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RE_1RA0LA_0RF1RA_0LD0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LE_1LA0RA_0LF1LA_0RD0LC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RF_1RE0LA_0LF1RC_1RE1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LF_1LE0RA_0RF1LC_1LE1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RA_1RF0LE_1LD0LD_0LC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LA_1LF0RE_1RD0RD_0RC0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_04 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LD0RB_1LG1LE_1LA0RF_1LB0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1RD0LB_1RG1RE_1RA0LF_1RB0RE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_05 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1LB_1RE0LC_0RC0RF_1RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RD1RB_1LE0RC_0LC0LF_1LE1LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_06 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_0RE0LA_1LA---_1RG0RE_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_0LE0RA_1RA---_1LG0LE_1LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_07 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RA_1LE1RG_1RC1LF_1LA1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LA_1RE1LG_1LC1RF_1RA1RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LD1LD_1RA1LC_1RF0RA_---1RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RD1RD_1LA1RC_1LF0LA_---1LG_0LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LB_1LC0LD_0RB0RF_0LE0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RB_1RC0RD_0LB0LF_0RE0LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0RB_1LB1LD_1RA0LF_1LG0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0LB_1RB1RD_1LA0RF_1RG0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0RF_1LA1LB_0RG0RF_1LD1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1LD0LF_1RA1RB_0LG0LF_1RD1LB_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1929_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LB_0RA0LE_1RD1LG_1RA---_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RB_0LA0RE_1LD1RG_1LA---_0RC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1RA_1LA0LE_1LD1LD_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD1LA_1RA0RE_1RD1RD_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_14 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_1RA0LA_1RF1RA_0LE1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LE_1LA0RA_1LF1LA_0RE1LC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_15 : ~halts (TM_from_str "1RB0LE_0LC---_1LD0LC_0LE0RE_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RD0RC_0RE0LE_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_16 : ~halts (TM_from_str "1RB0LE_0LC---_1LG0LD_1LE0RE_1RF0LF_1RC1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RG0RD_1RE0LE_1LF0RF_1LC1RA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_17 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LC_1LE0RC_0RA1LF_1LG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LD1RC_1RE0LC_0LA1RF_1RG0RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_18 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RE0LD_1LC1LD_0RG0LF_---1RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1LE0RD_1RC1RD_0LG0RF_---1LG_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_19 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LD1RC_0RA1LB_1LA---_1RG0LD_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1RD1LC_0LA1RB_1RA---_1LG0RD_0LC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_20 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LG0RD_1LE---_0RB0RA_1RE0LC_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1RG0LD_1RE---_0LB0LA_1LE0RC_0RF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_21 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1RA1LG_---1RF_0RB0LA_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1LA1RD_1LA1RG_---1LF_0LB0RA_0RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_22 : ~halts (TM_from_str "1RB0LE_0LC0RG_---1RD_1RE1RE_1LF0LB_1LA1LF_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_---1LD_1LE1LE_1RF0RB_1RA1RF_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_23 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RF1LA_0RE1LG_1LB0RA_0RE---_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1LF1RA_0LE1RG_1RB0LA_0LE---_0RF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1929_24 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA1RD_0RB1RF_1LF0LA_0RD0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RA1LD_0LB1LF_1RF0RA_0LD0RD_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
