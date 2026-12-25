(* CTL7D_133.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 133) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_00 : ~halts (TM_from_str "1RB1LD_0RC1RA_1LB1RC_---0LE_0LF0RG_0RB1LE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1RB1LC_---0RE_0RF0LG_0LB1RE_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_133_01 : ~halts (TM_from_str "1RB1LD_0RC1RA_1RD1RE_1LB0LA_1RF0RC_1RG1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1LD1LE_1RB0RA_1LF0LC_1LG1LC_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_02 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RG_1LE0RC_1LF0LD_1LA---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LG_1RE0LC_1RF0RD_1RA---_0RA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_03 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1LG_1RD1RE_1LA0LF_0LC1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1RG_1LD1LE_1RA0RF_0RC1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_04 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA1RD_1RE0RB_0LF1RF_---0LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA1LD_1LE0LB_0RF1LF_---0RG_0RC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_05 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RA_1LA0LA_0RF0RD_0RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LA_1RA0RA_0LF0LD_0LG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_06 : ~halts (TM_from_str "1RB1LD_1LB1RC_0RF0RD_1RE1LF_0LD0RA_0LA0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_0LF0LD_1LE1RF_0RD0LA_0RA0RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_07 : ~halts (TM_from_str "1RB1LD_1LB1RC_1RE0LD_1RF1LA_0RB---_1RD0RG_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_1LE0RD_1LF1RA_0LB---_1LD0LG_0RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_08 : ~halts (TM_from_str "1RB1LD_1LC---_1RG0LD_1LE0LA_0RF1LC_1RA1RC_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1LG0RD_1RE0RA_0LF1RC_1LA1LC_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_09 : ~halts (TM_from_str "1RB1LD_1LC0LC_0LD1LB_0RE0RG_1RF---_1RA0RD_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_0RD1RB_0LE0LG_1LF---_1LA0LD_0RF0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_10 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RA0LB_1LB1LE_1RF1LG_1RA0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RD_1LA0RB_1RB1RE_1LF1RG_1LA0LF_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_11 : ~halts (TM_from_str "1RB1LD_1LC0LE_---0LD_1LE0RG_1RF0RA_0LC1RD_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_---0RD_1RE0LG_1LF0LA_0RC1LD_0RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_12 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RE0LD_1RA0LA_1RB1RF_0LF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LE0RD_1LA0RA_1LB1LF_0RF0LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_13 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD1LB_0LC1RE_0LF0RF_1RG1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD1RB_0RC1LE_0RF0LF_1LG1RF_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_14 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RA_0LE0RE_1RA0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1RA1LA_0RE0LE_1LA0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_15 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RA_0LE0RE_1RA0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1RA1LA_0RE0LE_1LA0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_16 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA0LD_1RE0LA_0RF1RC_---1RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA0RD_1LE0RA_0LF1LC_---1LG_0LB1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_133_17 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RC1LA_0LF1RE_0RB0LE_0RA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1LC1RA_0RF1LE_0LB0RE_0LA1RG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_18 : ~halts (TM_from_str "1RB1LD_1LC0RF_---0LD_0LE1LC_1LA0RA_1RE1LG_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_---0RD_0RE1RC_1RA0LA_1LE1RG_1LG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_19 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LA0LD_1LE0LF_0RB0RG_1RB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RA0RD_1RE0RF_0LB0LG_1LB1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_20 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RA0LD_0LE1LG_1LA0RA_1RE0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1LA0RD_0RE1RG_1RA0LA_1LE0RC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_21 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LA0LD_1RE0LF_0RA0RC_1LA1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0RA0RD_1LE0RF_0LA0LC_1RA1RB_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_22 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LA0LD_1RE0LF_0RC0RA_1LA1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0RA0RD_1LE0RF_0LC0LA_1RA1RB_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_23 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RD0LC_0LE1RF_0LF1LD_0RB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0LD0RC_0RE1LF_0RF1RD_0LB0RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_133_24 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RE1RA_0RF0LE_1LB0LA_0RA1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LE1LA_0LF0RE_1RB0RA_0LA1LD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
