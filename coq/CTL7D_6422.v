(* CTL7D_6422.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6422) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_00 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LD1RD_1LF0RE_1LB0RD_0LB1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1RD1LD_1RF0LE_1RB0LD_0RB1RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_01 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE1LF_1RA1LG_0LB---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA0RD_1RE1RF_1LA1RG_0RB---_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_02 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LC1RA_0RB0LE_0RF---_1LG0RD_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RC1LA_0LB0RE_0LF---_1RG0LD_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LG1RD_0LE1RE_0LC1RF_0RB---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RG1LD_0RE1LE_0RC1LF_0LB---_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_04 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LC1RA_0RB0RD_1LF1LG_1LA---_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RC1LA_0LB0LD_1RF1RG_1RA---_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_05 : ~halts (TM_from_str "1RB0RE_0LC---_1RA0LD_1LC1LD_0RF1LE_1RG0LE_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1LA0RD_1RC1RD_0LF1RE_1LG0RE_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_06 : ~halts (TM_from_str "1RB0RE_0LC0RF_0RD1LB_1RE1LG_1LC1RE_0LD1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_0LD1RB_1LE1RG_1RC1LE_0RD1LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_07 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD---_0LD1RA_1LE0RF_1RC0RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD---_0RD1LA_1RE0LF_1LC0LG_0LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_08 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD1LE_1LA---_1LB1LF_0LF1RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD1RE_1RA---_1RB1RF_0RF1LA_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_09 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RB_---1LA_0LD0LF_1RB1LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1RD0LB_---1RA_0RD0RF_1LB1RG_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_10 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LA0LD_1LE---_1RF1LG_1RG0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1RA0RD_1RE---_1LF1RG_1LG0LA_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_11 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LC0LD_1LA0LC_0LF1RA_0RG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RC0RD_1RA0RC_0RF1LA_0LG0LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_12 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD---_1LE1LD_0RA0LD_1LA0RG_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LF_1RD---_1RE1RD_0LA0RD_1RA0LG_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1RA1LE_1LF0LC_1LA0RG_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1LA1RE_1RF0RC_1RA0LG_0RD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_14 : ~halts (TM_from_str "1RB0RG_0RC1LG_1LD1RF_0LE0LD_0RB1LD_1RG---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RG_1RD1LF_0RE0RD_0LB1RD_1LG---_1LA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6422_15 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0LB_1LE---_0RB0LF_1LF1LA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0RB_1RE---_0LB0RF_1RF1RA_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_16 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RE0LD_0RA1RA_1LF1LE_0RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LE0RD_0LA1LA_1RF1RE_0LA0RF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_17 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RA_1LA0LE_0RF0LD_1RA---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LA_1RA0RE_0LF0RD_1LA---_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6422_18 : ~halts (TM_from_str "1RB0RG_1RC1LA_1LD0RD_---0LE_1LF1RC_0RA1LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RA_1RD0LD_---0RE_1RF1LC_0LA1RE_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_19 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LC_1LE1RF_0RD0LG_1LD0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RC_1RE1LF_0LD0RG_1RD0LA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_20 : ~halts (TM_from_str "1RB1LB_1RC0LD_0RD1LG_0RE0RC_1LF---_0LF1RG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_0LD1RG_0LE0LC_1RF---_0RF1LG_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6422_21 : ~halts (TM_from_str "1RB1LB_1RC0LD_1RD0RA_1LE0RC_---1LF_0LG0LF_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1LD0LA_1RE0LC_---1RF_0RG0RF_1RB1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_22 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_0LF0LE_1LG0LD_1RA---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_0RF0RE_1RG0RD_1LA---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_23 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1LA_1LE0RD_0LE1RA_0RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD1RA_1RE0LD_0RE1LA_0LG0LB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6422_24 : ~halts (TM_from_str "1RB1LC_0RC1LA_0RD0RG_0RE1LG_1LF---_0LF1RA_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_0LD0LG_0LE1RG_1RF---_0RF1LA_0LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
