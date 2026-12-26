(* CTL7D_1644.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1644) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_00 : ~halts (TM_from_str "1RB0RC_1LA1LG_---0LD_1LE0LB_1RF1LE_1LB0RE_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RG_---0RD_1RE0RB_1LF1RE_1RB0LE_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_01 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1LC_1RE1LA_---0RF_1RG0LC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1RC_1LE1RA_---0LF_1LG0RC_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_02 : ~halts (TM_from_str "1RB0RC_1LC---_1LF1RD_1LG0RE_1LF1RA_0LG0LF_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RF1LD_1RG0LE_1RF1LA_0RG0RF_1LG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_03 : ~halts (TM_from_str "1RB0RC_1LC---_1RG0RD_1RA0LE_1LF1LD_1LD1RE_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LG0LD_1LA0RE_1RF1RD_1RD1LE_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_04 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RA0RE_1LD0RG_1LB1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LA0LE_1RD0LG_1RB1RB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_05 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RA1RD_0RE0LD_1LB1RF_0LA---_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LA1LD_0LE0RD_1RB1LF_0RA---_1RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_06 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD1LB_0LE0LD_1RF0RA_1RE0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD1RB_0RE0RD_1LF0LA_1LE0RG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_07 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RE0LD_1LB1LE_1RF1LD_---0RG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LE0RD_1RB1RE_1LF1RD_---0LG_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1644_08 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LA1LD_0LB---_0LC1RF_0RG1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RA1RD_0RB---_0RC1LF_0LG1LG_0LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_09 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1LC_0LE1RG_1LF0LG_1RB1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1RC_0RE1LG_1RF0RG_1LB1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_10 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LC0LE_1LD0LB_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RC0RE_1RD0RB_1LG---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_11 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_0RE1LF_---0LB_1LG0LC_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA1RD_0LE1RF_---0RB_1RG0RC_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_12 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD1RD_0RA1LE_1LF1RE_0RG0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD1LD_0LA1RE_1RF1LE_0LG0RG_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_13 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_0LE1LF_0LB0RE_1LG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA0RD_0RE1RF_0RB0LE_1RG1LA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_14 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RD0LB_0RF0RE_0RF---_1RA0LC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1LD0RB_0LF0LE_0LF---_1LA0RC_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_15 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_0LC0LE_1LF0LB_---1LG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA1RD_0RC0RE_1RF0RB_---1RG_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_16 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA0LD_1LC1RE_1LF1RF_---1LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA0RD_1RC1LE_1RF1LF_---1RG_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_17 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA1LD_0RE1LF_1LC0LE_1LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA1RD_0LE1RF_1RC0RE_1RG0RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1644_18 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_1LC1RE_1LF---_1RG0LC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA0RD_1RC1LE_1RF---_1LG0RC_1LA0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_19 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RG_1RA0LE_1LD1LF_1LE0RG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LG_1LA0RE_1RD1RF_1RE0LG_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_20 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD1LG_0RE1RA_1LA---_1LC1LB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1LD1RG_0LE1LA_1RA---_1RC1RB_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1644_21 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD0LC_1LA0LC_1RF1LA_0RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1RD0RC_1RA0RC_1LF1RA_0LA1LG_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_22 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD1RD_0LE0RE_1RA1LB_---1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RF_1RD1LD_0RE0LE_1LA1RB_---1RG_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_23 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD1LF_1RG0RE_0RA1LF_0LE1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD1RF_1LG0LE_0LA1RF_0RE1RF_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1644_24 : ~halts (TM_from_str "1RB0RC_1RC1RD_1LB1RA_---1RE_0LF0LE_0RG1LF_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LD_1RB1LA_---1LE_0RF0RE_0LG1RF_1LG1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
