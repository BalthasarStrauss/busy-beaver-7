(* CTL7D_844.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 844) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_00 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD0RE_1RC0LA_1RF0RB_0LG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RD0LE_1LC0RA_1LF0LB_0RG1LB_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA---_1RG1LE_1RE1LF_1RB1LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA---_1LG1RE_1LE1RF_1LB1RD_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LA0LE_1LD0LC_1RG---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1RA0RE_1RD0RC_1LG---_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1LF_1LA0LE_1LC1LE_1RD0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1RF_1RA0RE_1RC1RE_1LD0LG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LE_1RF1LD_1RF1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LE_1RA0RE_1LF1RD_1LF1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LC_1RF---_0RG1RD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RC_1LF---_0LG1LD_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_06 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0LE_1RA0LC_1LF0RB_---0LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0RE_1LA0RC_1RF0LB_---0RG_1LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RA_0LG0LE_1LC0RF_1LG0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LA_0RG0RE_1RC0LF_1RG0LC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RF_1LA0LA_1RB1RC_0RD0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LF_1RA0RA_1LB1LC_0LD0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RE_0LA1LD_0RB1RF_1RG1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LE_0RA1RD_0LB1LF_1LG1LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD1LC_0LF1LE_1LA1LE_0RB0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_0RD1RC_0RF1RE_1RA1RE_0LB0RG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD1RA_---1LE_1RG0LF_0LB1LD_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_0RD1LA_---1RE_1LG0RF_0RB1RD_0RF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_844_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD1RA_1RE0LE_1LA1RF_1LD---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD1LA_1LE0RE_1RA1LF_1RD---_1RA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RE_1RA0LA_1RF1RA_1RB1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LE_1LA0RA_1LF1LA_1LB1LC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RF_0RE0LA_0LF1RC_1RE1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LF_0LE0RA_0RF1LC_1LE1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_15 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1LF_1LE0LA_0LB1LG_---0RB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1RF_1RE0RA_0RB1RG_---0LB_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_844_16 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD1RF_1LE1RG_0LF0RD_0RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_0LD1LF_1RE1LG_0RF0LD_0LA0RE_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_17 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_0LA0RD_---0LG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_0RA0LD_---0RG_0RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_18 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RE_0RC1LE_0LF0RB_1RB---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LE_0LC1RE_0RF0LB_1LB---_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_19 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RF_1LG1LE_0LA1RA_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA1LF_1RG1RE_0RA1LA_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_20 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD1RF_1RE1RB_1LA1LE_0RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD1LF_1LE1LB_1RA1RE_0LG1LB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_21 : ~halts (TM_from_str "1RB0LE_0LC---_1LF1LD_0RA0LC_1LC1RF_1RE0RG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RF1RD_0LA0RC_1RC1LF_1LE0LG_1LE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_22 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LE1LA_0RC1LD_1LF0LG_1LA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1RE1RA_0LC1RD_1RF0RG_1RA1LD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_23 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0LA_0LE1RB_0RF1LF_1RG1RA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD0RA_0RE1LB_0LF1RF_1LG1LA_1RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_844_24 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LE_0LA0RA_0RF0LG_1LC1RE_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1RE_0RA0LA_0LF0RG_1RC1LE_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
