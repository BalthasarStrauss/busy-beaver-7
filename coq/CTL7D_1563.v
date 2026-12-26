(* CTL7D_1563.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1563) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_00 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LF1LD_0RE0LB_0LG0LB_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RF1RD_0LE0RB_0RG0RB_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RA1LD_0RE1RE_0RC0LF_1LB1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0LA1RD_0LE1LE_0LC0RF_1RB1RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_02 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RA1LD_0RE1RE_0RC0LF_1RG0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0LA1RD_0LE1LE_0LC0RF_1LG0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_03 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RA1LD_1RE1RF_0RC0LB_0LG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0LA1RD_1LE1LF_0LC0RB_0RG0RC_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_04 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD0LB_1RE0RG_---0RA_1LC1LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD0RB_1LE0LG_---0LA_1RC1RG_1RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_05 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1LB_1RE0LC_0LE0LB_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD1RB_1LE0RC_0RE0RB_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_06 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1LC_0RE0LF_1RG0RB_1LB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD1RC_0LE0RF_1LG0LB_1RB0RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_07 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1RC_0LF0LE_1LA0LC_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD1LC_0RF0RE_1RA0RC_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_08 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LE0LD_0LB0LC_1RA0LG_1RA---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RE0RD_0RB0RC_1LA0RG_1LA---_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_09 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LE0LD_0LB0LC_1RA1LG_1RA---_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RE0RD_0RB0RC_1LA1RG_1LA---_0LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1563_10 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LE0RA_0RB---_1LG1LA_1RC0LE_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RE0LA_0LB---_1RG1RA_1LC0RE_0LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_11 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LE0RA_0RC0RG_1LF0LC_1RB0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RE0LA_0LC0LG_1RF0RC_1LB0RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_12 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LF1LD_0RE0LE_1RG0LB_1RB1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RF1RD_0LE0RE_1LG0RB_1LB1LA_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_13 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LF1LD_0RE0LG_---0LB_1RB1RA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RF1RD_0LE0RG_---0RB_1LB1LA_1LB0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_14 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA1LD_1LC0LE_1LD0RC_0LE1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1LA1RD_1RC0RE_1RD0LC_0RE1LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_15 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RE0LD_0RE0LC_1RA1RG_0LA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1LE0RD_0LE0RC_1LA1LG_0RA1LB_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_16 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RF0LD_0RE0LG_0LC1LE_1RA---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1LF0RD_0LE0RG_0RC1RE_1LA---_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_17 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RF0LD_0RE1LC_0LC1LE_1RA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1LF0RD_0LE1RC_0RC1RE_1LA0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_18 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_1RE0LF_1RA1LG_1LA1RB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_---0RD_1LE0RF_1LA1RG_1RA1LB_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_19 : ~halts (TM_from_str "1RB1RD_1LC0RG_---1RA_1LE1RB_1RF1LF_0LA0LE_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_---1LA_1RE1LB_1LF1RF_0RA0RE_1LC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_20 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LD0LB_1RE1LF_0RA0RB_1RF0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RD0RB_1LE1RF_0LA0LB_1LF0LC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_21 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LD0LC_0RE1RB_0RF1RD_1LB1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RD0RC_0LE1LB_0LF1LD_1RB1LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_22 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE0LD_0RB0LC_1RF0LA_0LG---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RE0RD_0LB0RC_1LF0RA_0RG---_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_23 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LF0LD_0RE0LC_1LC---_1RA0LA_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RF0RD_0LE0RC_1RC---_1LA0RA_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1563_24 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RA1LB_1LF1RE_1RA0RD_0LC0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0LA1RB_1RF1LE_1LA0LD_0RC0RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
