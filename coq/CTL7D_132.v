(* CTL7D_132.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 132) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_00 : ~halts (TM_from_str "1RB1LC_1RC1RG_0RD0RE_1LD1LE_1LA1RF_---0RG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_0LD0LE_1RD1RE_1RA1LF_---0LG_1LB0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_01 : ~halts (TM_from_str "1RB1LD_0LB0RC_1RD0LE_1LA0LF_1LC1RE_1LG1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB0LC_1LD0RE_1RA0RF_1RC1LE_1RG1LA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_02 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LG0LD_1LA---_1RF1LB_0RB0RF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_1RG0RD_1RA---_1LF1RB_0LB0LF_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_03 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LD1RC_0RF0LE_1LB0LA_0RA1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_1RD1LC_0LF0RE_1RB0RA_0LA1LD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_04 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LD1RC_0RF0LE_1LB0LA_0RA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_1RD1LC_0LF0RE_1RB0RA_0LA1LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_05 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LD1RC_0RF0LE_1LB0LA_0RA1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_1RD1LC_0LF0RE_1RB0RA_0LA1LD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_06 : ~halts (TM_from_str "1RB1LD_0LC1RG_1LD1LC_1RE0LA_1RA0RF_1LC0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_1RD1RC_1LE0RA_1LA0LF_1RC0LD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_07 : ~halts (TM_from_str "1RB1LD_0LC1RG_1LD1LC_1RE0LA_1RA0RF_1LC0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_1RD1RC_1LE0RA_1LA0LF_1RC0LD_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_132_08 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RE_1LB0LA_0RF0RC_1RG0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LE_1RB0RA_0LF0LC_1LG0RF_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_132_09 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RE_1LB0LA_1RF0RC_0RG1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LE_1RB0RA_1LF0LC_0LG1LC_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_132_10 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RE_1LB0LA_1RF0RC_0RG1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LE_1RB0RA_1LF0LC_0LG1LC_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_132_11 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RE_1LB0LA_1RF0RC_0RG1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LE_1RB0RA_1LF0LC_0LG1LC_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_132_12 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RE_1LB0LA_1RF0RC_0RG1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LE_1RB0RA_1LF0LC_0LG1LC_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_13 : ~halts (TM_from_str "1RB1LD_0RC0LD_0RD1RG_1RE1RB_1LF0LF_1LA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_0LD1LG_1LE1LB_1RF0RF_1RA0RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_14 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD0RE_1RE0LF_0LA1LE_1LG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD0LE_1LE0RF_0RA1RE_1RG0LA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_15 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD0RE_1RE0LF_0LA1LE_1LG0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD0LE_1LE0RF_0RA1RE_1RG0LG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_16 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RB_1LA0LB_1RF1LE_---1RG_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD1LB_1RA0RB_1LF1RE_---1LG_0LC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_17 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RG_1RB0RG_0LA1LF_1LE1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD1LG_1LB0LG_0RA1RF_1RE1RE_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_18 : ~halts (TM_from_str "1RB1LD_0RC0RA_0RD0RA_0LE1LD_1LF1LE_0LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LA_0LD0LA_0RE1RD_1RF1RE_0RA0RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_19 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RG_1RE1RB_1LF0LF_1LA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LG_1LE1LB_1RF0RF_1RA0RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_20 : ~halts (TM_from_str "1RB1LD_0RC0RC_1RD1RF_1LE0LD_1RG1LA_1RC0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LC_1LD1LF_1RE0RD_1LG1RA_1LC0LE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_21 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD0RD_0RE1LE_1LF0LG_1LA---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0RD0LD_0LE1RE_1RF0RG_1RA---_1LA0RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_22 : ~halts (TM_from_str "1RB1LD_0RC0RF_0LD1RG_1RE0LE_1LA1LE_1RB0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_0RD1LG_1LE0RE_1RA1RE_1LB0LD_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_23 : ~halts (TM_from_str "1RB1LD_0RC1LA_1RD1RF_0LB0RE_1RA0LF_0LG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RA_1LD1LF_0RB0LE_1LA0RF_0RG---_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_132_24 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD1RE_1LA0LE_0RC0LF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RB_1RD1LE_1RA0RE_0LC0RF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
