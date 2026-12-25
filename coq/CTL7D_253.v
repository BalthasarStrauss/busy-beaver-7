(* CTL7D_253.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 253) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_00 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF0LB_1LG---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF0RB_1RG---_1LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_01 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_1RE1LA_1LF0LG_0LC1LF_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_1LE1RA_1RF0RG_0RC1RF_0RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_02 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LE_1LD0LA_1RF1LE_0RA1RG_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD1RE_1RD0RA_1LF1RE_0LA1LG_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_03 : ~halts (TM_from_str "1RB0LC_0RC0LA_0LD0RE_1LB1LF_1RC1RG_1LD---_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RA_0RD0LE_1RB1RF_1LC1LG_1RD---_0LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_04 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0LF_1RE0LG_1LA1RD_0RD1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0RF_1LE0RG_1RA1LD_0LD1RA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_05 : ~halts (TM_from_str "1RB0LC_0RC0LC_1RD1LF_1RE0LD_1LA0RG_0RD0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_1LD1RF_1LE0RD_1RA0LG_0LD0RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_06 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LA0RF_1LF1RE_1LB---_1RG0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RD_1RA0LF_1RF1LE_1RB---_1LG0LA_1LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_07 : ~halts (TM_from_str "1RB0LC_0RC0LD_1RD1RE_1LB0LF_0RA0RG_1RE1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RD_1LD1LE_1RB0RF_0LA0LG_1LE1RD_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_08 : ~halts (TM_from_str "1RB0LC_0RC0LD_1RD1RE_1LB1LF_1RA0RG_0LB1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RD_1LD1LE_1RB1RF_1LA0LG_0RB1RD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_09 : ~halts (TM_from_str "1RB0LC_0RC0LE_0RD0LA_1LE0LA_1LF0LG_1LB0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_0LD0RA_1RE0RA_1RF0RG_1RB0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_10 : ~halts (TM_from_str "1RB0LC_0RC0LE_0RD0LA_1LE0RB_1LF1LB_1LG---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_0LD0RA_1RE0LB_1RF1RB_1RG---_1RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_11 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD0RF_1LE1RA_1RD0LB_1RD1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD0LF_1RE1LA_1LD0RB_1LD1LG_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_12 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD0RF_1LE1LA_---0LF_1RG1LF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD0LF_1RE1RA_---0RF_1LG1RF_1RD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_13 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD1LE_1LC0RB_1RD1LA_1RC1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RF_1LD1RE_1RC0LB_1LD1RA_1LC1RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_14 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1LE_0LA0RE_1RF1RD_0RF1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1RE_0RA0LE_1LF1LD_0LF1LB_---1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_253_15 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RB_1LE1RC_0LA0RF_0LD0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0LB_1RE1LC_0RA0LF_0RD0RG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_16 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD---_1RE0LD_1RF0RA_1LG0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1LD---_1LE0RD_1LF0LA_1RG0RG_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_17 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD1LC_1LA0RE_0RF1RG_---1RC_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1LD1RC_1RA0LE_0LF1LG_---1LC_1LA1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_18 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA---_1RE0RF_1LF1LB_1LA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RA---_1LE0LF_1RF1RB_1RA0RG_1RF0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_19 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LE_1RE0RC_1LC1RF_1LA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RA0RE_1LE0LC_1RC1LF_1RA0LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_20 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LE_1RE0RC_1LC1RF_1LA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RA0RE_1LE0LC_1RC1LF_1RA1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_21 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LG_1RE0RC_1LF1RG_---0LE_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RA0RG_1LE0LC_1RF1LG_---0RE_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_22 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LA_1LA0LG_0RC0RF_1RE0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0RA_1RA0RG_0LC0LF_1LE0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_253_23 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0LB_1LA0LG_1RF1LE_0RA0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0RB_1RA0RG_1LF1RE_0LA0LD_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_253_24 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LA_0LA1RE_1RF0LE_0RC0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RA_0RA1LE_1LF0RE_0LC0LG_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
