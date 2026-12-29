(* CTL7D_6450.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6450) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_1LA0RE_1LC1RD_0RF1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_1RA0LE_1RC1LD_0LF1LE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LE_0LF1LF_0RB---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LA0RD_1RA1RE_0RF1RF_0LB---_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_---0LE_1LA1RF_1RC0RB_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LF_---0RE_1RA1LF_1LC0LB_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_03 : ~halts (TM_from_str "1RB0RA_1LC1LG_---0LD_1LE0RA_1RF0LG_1RD1RE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_---0RD_1RE0LA_1LF0RG_1LD1LE_0RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6450_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LB_1LF0LA_1LG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RE0RD_1RC0RB_1RF0RA_1RG---_1LA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_05 : ~halts (TM_from_str "1RB0RB_0LC1RA_0RA1RD_1RE1LE_1LE0LF_---1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LA_0LA1LD_1LE1RE_1RE0RF_---1RG_1RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6450_06 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_1LE0RA_1LF1RB_1LB1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0LD0RC_1RE0LA_1RF1LB_1RB1RG_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6450_07 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LD1RA_1LF1RE_0RA---_1RB0LF_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RD1LA_1RF1LE_0LA---_1LB0RF_1LC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_08 : ~halts (TM_from_str "1RB0RD_0LC1RD_---1LD_1RA0LE_0LA1LF_0RC1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LD_---1RD_1LA0RE_0RA1RF_0LC1RG_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_09 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LC1RA_0RE1RE_0RB1LF_1LD0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RC1LA_0LE1LE_0LB1RF_1RD0LA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_10 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD1LF_0LD1RA_0RC0RE_1LG0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD1RF_0RD1LA_0LC0LE_1RG0RE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_11 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0RG_---0LA_0RF1LC_1LB1RF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0LG_---0RA_0LF1RC_1RB1LF_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_12 : ~halts (TM_from_str "1RB0RF_0LB1RC_1RD1LG_0RE0RA_1LE0LB_0RC0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1LD1RG_0LE0LA_1RE0RB_0LC0LD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_13 : ~halts (TM_from_str "1RB0RF_0LC0LD_---1LA_1RF1LE_0RF0LB_1RG0LD_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_---1RA_1LF1RE_0LF0RB_1LG0RD_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_14 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LE1LD_0LB1RF_1RA---_1RD0RC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RG_1RE1RD_0RB1LF_1LA---_1LD0LC_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_15 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD---_0LD1RA_1LF0RA_0RB0RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD---_0RD1LA_1RF0LA_0LB0LG_1LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_16 : ~halts (TM_from_str "1RB0RF_0RC1RG_0RD1LF_1LE---_0LE1RA_1LF0RB_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_0LD1RF_1RE---_0RE1LA_1RF0LB_1RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_17 : ~halts (TM_from_str "1RB0RF_1LC0RA_---0LD_1LE1RA_1RF0LG_1RB0RE_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_---0RD_1RE1LA_1LF0RG_1LB0LE_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_18 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LG_1LG1LE_0LE1RA_0RB0RF_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RG_1RG1RE_0RE1LA_0LB0LF_1RC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_19 : ~halts (TM_from_str "1RB0RG_0RC1RE_0LD0RA_1LB0LG_0LC1LF_---0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_0RD0LA_1RB0RG_0RC1RF_---0RG_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_20 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD1RC_1RA0LE_1LA0LG_1RB0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD1LC_1LA0RE_1RA0RG_1LB0LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_21 : ~halts (TM_from_str "1RB1LB_0RC0RB_0RD1LE_1RE---_1LE1LF_1LG0RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_0LD1RE_1LE---_1RE1RF_1RG0LE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_22 : ~halts (TM_from_str "1RB1LB_1LA0RC_0RD0RB_1RE0LE_1LE1LF_1RD0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_0LD0LB_1LE0RE_1RE1RF_1LD0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_23 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RE0LD_1LA1LG_1LA0RF_1RE0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1LE0RD_1RA1RG_1RA0LF_1LE0RB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6450_24 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LD0RE_1LE1RA_1LB1LF_1RG0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RD0LE_1RE1LA_1RB1RF_1LG0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
