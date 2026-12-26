(* CTL7D_1517.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1517) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_00 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD0RA_1LB---_1LF1RC_0LC1LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD0LA_1RB---_1RF1LC_0RC1RD_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_01 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_02 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD1RD_1LE1LA_1LF---_1LC0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_0LD1LD_1RE1RA_1RF---_1RC0RG_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1517_03 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RD_0LE---_1LA0RF_1RE0LE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LD_0RE---_1RA0LF_1LE0RE_1RF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_04 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LC_0LE1LF_1RA1LB_1LA0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RC_0RE1RF_1LA1RB_1RA0LC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_05 : ~halts (TM_from_str "1RB0LG_0RC1RG_1LD0RE_1LE---_0LD1LF_0RA0LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_1RD0LE_1RE---_0RD1RF_0LA0RF_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_06 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RE0LD_1RC1LC_1LD1RF_0RA1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1LE0RD_1LC1RC_1RD1LF_0LA1LA_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_07 : ~halts (TM_from_str "1RB0LG_1LC0LF_---0LD_1LE1LD_0RF0LA_0RA1RF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_---0RD_1RE1RD_0LF0RA_0LA1LF_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_08 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD1LB_---0RE_1LF1LC_0LC0LE_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LD1RB_---0LE_1RF1RC_0RC0RE_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1517_09 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_0LE1LG_1RA1LF_---0RD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_0RE1RG_1LA1RF_---0LD_0RA0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE0RB_0RB1LA_1RF---_1LD1LF_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE0LB_0LB1RA_1LF---_1RD1RF_1RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA1LD_0RE1LC_1RA1LF_1RE0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RA1RD_0LE1RC_1LA1RF_1LE0RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1517_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_0LE1LG_1LF1RF_1RB1RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---0RD_0RE1RG_1RF1LF_1LB1LG_1RA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_13 : ~halts (TM_from_str "1RB0LG_1LC1LA_0LD0LC_1RD0RE_0RF---_1LG1RF_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_0RD0RC_1LD0LE_0LF---_1RG1LF_0RB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_14 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE0RD_1RF1RC_0LF0LC_1RA1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RE0LD_1LF1LC_0RF0RC_1LA1RA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_15 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RE1LA_1LC0RC_1RF1RD_1RA---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LE1RA_1RC0LC_1LF1LD_1LA---_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_16 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_1RE0LA_0LB0RF_1LA1RE_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_1LE0RA_0RB0LF_1RA1LE_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_17 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RB1LD_0LE0RC_1RC0LA_---0RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LB1RD_0RE0LC_1LC0RA_---0LA_1LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_18 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RE_1RF0LC_0RC1LA_1RE1LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LE_1LF0RC_0LC1RA_1LE1RF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_19 : ~halts (TM_from_str "1RB0LG_1RC0LB_1LD1LC_1RF1LE_0RA1LB_0RG1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1RD1RC_1LF1RE_0LA1RB_0LG1LF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_20 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RA_1RE---_0LF1LA_0RB1LE_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LA_1LE---_0RF1RA_0LB1RE_1RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_21 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD0RA_1LA1LE_1LC1LF_1LC---_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_0RD0LA_1RA1RE_1RC1RF_1RC---_0LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_22 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RA_0RG1LE_---1LF_0LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0LA_0LG1RE_---1RF_0RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_23 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RD_1RC1RE_1LB---_1RA1LG_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0LD_1LC1LE_1RB---_1LA1RG_0RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1517_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RB_1LA1RE_1LF1LA_---1LD_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0RD0LB_1RA1LE_1RF1RA_---1RD_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
