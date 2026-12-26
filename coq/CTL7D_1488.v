(* CTL7D_1488.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1488) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_00 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LE0LD_0LC0RA_0RF0LF_1RE1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_0RE0RD_0RC0LA_0LF0RF_1LE1RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_01 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LD0RD_---1LE_1LF0LG_1RG0LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RD0LD_---1RE_1RF0RG_1LG0RF_1LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_02 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LD1RA_0LE1LE_0LF0LD_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RD1LA_0RE1RE_0RF0RD_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_03 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LE0LD_1LC0RG_1LF1LC_1LG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RE0RD_1RC0LG_1RF1RC_1RG---_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_04 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LE0LD_1LC0RG_1LF1RG_1LG---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RE0RD_1RC0LG_1RF1LG_1RG---_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_05 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_06 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_07 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RE0LD_1LC0LC_1RA0RF_1RE0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1LE0RD_1RC0RC_1LA0LF_1LE0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1488_08 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RE1LD_0RD0LC_1RA0LF_---1LC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1LE1RD_0LD0RC_1LA0RF_---1RC_1LE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_09 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_1LE1LD_0RF0LA_0RD1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0RD1LE_1RE1RD_0LF0RA_0LD1LG_0LA0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_10 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RF_1LE1RG_0LF1LG_1LG0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0LD0LF_1RE1LG_0RF1RG_1RG0LD_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_11 : ~halts (TM_from_str "1RB1RC_1RC---_0RD1RA_1RE0RG_1LF1LF_1RA1LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0LD1LA_1LE0LG_1RF1RF_1LA1RG_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_12 : ~halts (TM_from_str "1RB1RC_1RC---_1LA0RD_1LD0LE_1RG0LF_1LE0LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RA0LD_1RD0RE_1LG0RF_1RE0RE_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_13 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0LG_0LE1LD_0RF0LC_1RG1RC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0RG_0RE1RD_0LF0RC_1LG1LC_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_14 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RA_1LE1LD_0LF0LE_0RG0LD_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LA_1RE1RD_0RF0RE_0LG0RD_1LG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_15 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RE_1LE1LD_1RC1RF_1RA0LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LE_1RE1RD_1LC1LF_1LA0RG_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_16 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RG_1LF0LE_1LC0RE_0RA0LF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LG_1RF0RE_1RC0LE_0LA0RF_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_17 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RD_0RG0LE_0LA0LF_1LE1LE_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LD_0LG0RE_0RA0RF_1RE1RE_0LA0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_18 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RE_0RA0LA_0RF1LF_1RD0LG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LE_0LA0RA_0LF1RF_1LD0RG_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_19 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RE_1LF0RC_1RD0RG_1LE1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LE_1RF0LC_1LD0LG_1RE1RG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_20 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RG_0LF1LE_1LA1LF_0LA1LD_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LG_0RF1RE_1RA1RF_0RA1RD_1LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_21 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0RB_0RE0LC_1RF0LG_1RG0LA_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1LD0LB_0LE0RC_1LF0RG_1LG0RA_1RE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_22 : ~halts (TM_from_str "1RB1RC_1RC---_1RD1LG_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1LD1RG_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_23 : ~halts (TM_from_str "1RB1RC_1RC0LA_1LD1RF_0LE1LD_0RF0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RA_1RD1LF_0RE1RD_0LF0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1488_24 : ~halts (TM_from_str "1RB1RC_1RC0LB_0LD1RF_1LE1LD_1RA0LE_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_0RD1LF_1RE1RD_1LA0RE_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
