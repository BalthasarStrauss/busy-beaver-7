(* CTL7D_1960.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1960) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE0LD_1LB0LD_1RB1RA_0RC1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LE0RD_1RB0RD_1LB1LA_0LC1LG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RA1RE_0LB---_0LG0LF_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LA1LE_0RB---_0RG0RF_1LB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1960_02 : ~halts (TM_from_str "1RB1RF_1LC0RF_---1LD_0LE1RG_1RA0LD_1LC0RD_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_---1RD_0RE1LG_1LA0RD_1RC0LD_0LE0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_1LE---_0RA0LB_1LG0RD_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE0RD_1RE---_0LA0RB_1RG0LD_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_04 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RA0RD_---1LE_0LB1LB_1LB0RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LA0LD_---1RE_0RB1RB_1RB0LG_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_05 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG1RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_06 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LE1LD_0LC0RA_1RD1LC_0RG0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1RE1RD_0RC0LA_1LD1RC_0LG0LA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1960_07 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RD0LC_1RE1RG_1LE0RF_0RE0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1LD0RC_1LE1LG_1RE0LF_0LE0RB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_08 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LB_1RA1LG_0RE0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RB_1LA1RG_0LE0RB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD1LB_---0RA_1LA0RG_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD1RB_---0LA_1RA0LG_1RC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA1LD_1LC0LC_1RB0RF_0RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RA1RD_1RC0RC_1LB0LF_0LG1LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_11 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LA_1RC1LE_0LF0LD_1RB0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RA_1LC1RE_0RF0RD_1LB0RG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_12 : ~halts (TM_from_str "1RB1RF_1RC1LA_1RD0RG_1LE0LF_0RB0LD_1LD0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1LD0LG_1RE0RF_0LB0RD_1RD0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_13 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD1RC_1LE1LD_1RA0LE_1RG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD1LC_1RE1RD_1LA0RE_1LG0LE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_14 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD1RC_1LE1LD_1RA0LE_1RG0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD1LC_1RE1RD_1LA0RE_1LG0LE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_15 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD1RE_1LE1LD_1RA0LE_0RG0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD1LE_1RE1RD_1LA0RE_0LG0LE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_16 : ~halts (TM_from_str "1RB1RF_1RC1RG_0LD---_0LE1LD_0LF0LE_1LG1RA_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_0RD---_0RE1RD_0RF0RE_1RG1LA_1LG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_17 : ~halts (TM_from_str "1RB1RF_1RC1RG_0LD---_0LE1LD_0LF0RC_1LG1RA_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_0RD---_0RE1RD_0RF0LC_1RG1LA_1LG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_18 : ~halts (TM_from_str "1RB1RF_1RC1RG_0LD1LC_1RF1LE_1RF0LE_1RA0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_0RD1RC_1LF1RE_1LF0RE_1LA0LD_0RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_19 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD---_0LE1LE_0RF0LD_0RA0LC_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD---_0RE1RE_0LF0RD_0LA0RC_1LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_20 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0LC_1LE1LD_1RA0LE_---1RG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0RC_1RE1RD_1LA0RE_---1LG_0LE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1960_21 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RD_1RA0LE_1RB0LD_1RD---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0LD_1LA0RE_1LB0RD_1LD---_0LE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_22 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RE_1LF1LE_0RF0RD_1RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0LE_1RF1RE_0LF0LD_1LA0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_23 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LC_0RA0LE_1LD0LE_0RA1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RC_0LA0RE_1RD0RE_0LA1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1960_24 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LC_0RE0LD_0LC1LF_0RA1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RC_0LE0RD_0RC1RF_0LA1LA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
