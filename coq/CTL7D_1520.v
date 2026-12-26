(* CTL7D_1520.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1520) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_00 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_01 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_1LE0RA_1LF1LE_1RC0LF_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_1RE0LA_1RF1RE_1LC0RF_0LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_02 : ~halts (TM_from_str "1RB0RC_0LC---_1LG1RD_1RE1LF_1LC1RA_0LG1LD_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RG1LD_1LE1RF_1RC1LA_0RG1RD_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_03 : ~halts (TM_from_str "1RB0RC_0LC---_1RD1LD_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LD1RD_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1520_04 : ~halts (TM_from_str "1RB0RC_0LC0LG_1LF1RD_1LE0RA_1LB1LD_1RC---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_1RF1LD_1RE0LA_1RB1RD_1LC---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_05 : ~halts (TM_from_str "1RB0RC_0LC1LF_1RD0LD_1RE1LG_1LB0LA_1LA1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RF_1LD0RD_1LE1RG_1RB0RA_1RA1RB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_06 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD1LC_1LE0RE_1RF0LC_---0RB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD1RC_1RE0LE_1LF0RC_---0LB_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_07 : ~halts (TM_from_str "1RB0RC_0RC1LD_1LA0RB_0LE1LD_1RF1LC_1RG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RD_1RA0LB_0RE1RD_1LF1RC_1LG0RC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_08 : ~halts (TM_from_str "1RB0RC_0RC1RA_0RD0LF_1RE0RG_1LA0RF_1LG---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LA_0LD0RF_1LE0LG_1RA0LF_1RG---_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_09 : ~halts (TM_from_str "1RB0RC_0RC1RC_1RD0LD_1RE1LG_1LF0LA_0LB1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LC_1LD0RD_1LE1RG_1RF0RA_0RB1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_10 : ~halts (TM_from_str "1RB0RC_0RC1RD_1LA1LF_0RE0RB_0LC---_1LG0RA_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LD_1RA1RF_0LE0LB_0RC---_1RG0LA_1RC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_11 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1LC_1RE0LE_0RF1LA_1LG0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RD1RC_1LE0RE_0LF1RA_1RG0LC_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_12 : ~halts (TM_from_str "1RB0RC_1LA---_1RB1RD_1LE0RC_0LF1LD_0LG0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LB1LD_1RE0LC_0RF1RD_0RG0LD_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_13 : ~halts (TM_from_str "1RB0RC_1LA---_1RE1LD_1LC1LF_1RF0LE_1RG0LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LE1RD_1RC1RF_1LF0RE_1LG0RC_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_14 : ~halts (TM_from_str "1RB0RC_1LA---_1RF1LD_0LE0RE_1RF0LF_1RG1LA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LF1RD_0RE0LE_1LF0RF_1LG1RA_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_15 : ~halts (TM_from_str "1RB0RC_1LA0RC_1LF1RD_0RE1RB_1LF---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LC_1RF1LD_0LE1LB_1RF---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_16 : ~halts (TM_from_str "1RB0RC_1LA0RC_1LF1RD_1RE1RB_0LB---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LC_1RF1LD_1LE1LB_0RB---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_17 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RE1LD_0LC0LD_1RA0RD_0RC0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_1LE1RD_0RC0RD_1LA0LD_0LC0LG_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_18 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_19 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1LC_1LA0LC_---1RF_0LG0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1RC_1RA0RC_---1LF_0RG0LG_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1520_20 : ~halts (TM_from_str "1RB0RC_1LA1RG_1LD0LC_1LE0LA_0RF1LA_---1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LG_1RD0RC_1RE0RA_0LF1RA_---1LA_0LC0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_21 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LD_1RE0LG_1LF0LA_0RE1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RD_1LE0RG_1RF0RA_0LE1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_22 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LD_1RE1LG_1LF0LA_0RE1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RD_1LE1RG_1RF0RA_0LE1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_23 : ~halts (TM_from_str "1RB0RC_1LC---_1LD0LC_1LE0LE_0RF1RE_0RG1RA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RD0RC_1RE0RE_0LF1LE_0LG1LA_1RG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1520_24 : ~halts (TM_from_str "1RB0RC_1LC---_1LE1RD_1RF0LE_0LA1LD_0RA1RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RE1LD_1LF0RE_0RA1RD_0LA1LG_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
