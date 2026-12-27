(* CTL7D_6078.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6078) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_00 : ~halts (TM_from_str "1RB1LF_1LC1LE_1RA0LD_0RD1RE_1LA0RF_1LG0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_1LA0RD_0LD1LE_1RA0LF_1RG0RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_01 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LE1RF_0LA0LB_1LC0RG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RE1LF_0RA0RB_1RC0LG_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_02 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LC0RD_1RE1RD_1LA0LG_1LC1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0RC0LD_1LE1LD_1RA0RG_1RC1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_03 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD1RB_1LE1RA_0LA0RG_---1LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD1LB_1RE1LA_0RA0LG_---1RD_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_04 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0LA_---1RE_1LF1LE_1RB0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0RA_---1LE_1RF1RE_1LB0RG_1RB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_05 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD1LG_1LE1RD_---1LF_0RD0LC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD1RG_1RE1LD_---1RF_0LD0RC_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6078_06 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LC0RD_1LE0RA_1LF0LE_1RD1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RC0LD_1RE0LA_1RF0RE_1LD1RE_---0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_07 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0LF_1RE---_1LA1RA_1LB0LB_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD0RF_1LE---_1RA1LA_1RB0RB_0LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_08 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0RD_0RE0LA_1LC0LA_0RF1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA0LD_0LE0RA_1RC0RA_0LF1LD_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_09 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0RF0LC_0RF0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD1RA_0RE0LE_0LF0RC_0LF0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_10 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RF_0RF0LC_0RB0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD1RA_0RE0LF_0LF0RC_0LB0RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6078_11 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD1RC_1LE0LA_0RF1LD_---0RG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD1LC_1RE0RA_0LF1RD_---0LG_0RE1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE1LC_1LF0LD_1RF0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0RA_1RE1RC_1RF0RD_1LF0LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_13 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD---_1LE1LB_1LG1LF_0LF1RA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD---_1RE1RB_1RG1RF_0RF1LA_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_14 : ~halts (TM_from_str "1RB1LG_0RC1RB_0LD1RA_1LE---_0RE1LF_0RC0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0RD1LA_1RE---_0LE1RF_0LC0RG_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_15 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1LE1LA_0RD0LF_0LC1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RD_1RE1RA_0LD0RF_0RC1RB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_16 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1RB_1LE0LA_0LC1LF_1RF0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1LB_1RE0RA_0RC1RF_1LF0LC_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_17 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RE0LD_0RG0LB_0RF---_0LA1RD_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_18 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LB1LA_1LB0RE_0RF0RD_0LD0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RB1RA_1RB0LE_0LF0LD_0RD0LB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_19 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RE_0RC0LD_1RF1LE_1RB1RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LE_0LC0RD_1LF1RE_1LB1LA_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_20 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0RB_1LA0LE_0LF0LD_---0LA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0LB_1RA0RE_0RF0RD_---0RA_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LE_1LE1RD_0RD1LF_1LA1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0RE_1RE1LD_0LD1RF_1RA1RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_22 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_0RD0LC_1RF---_0RB0RF_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_0LD0RC_1LF---_0LB0LF_1RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6078_23 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD0RB_0LA1LE_1LG0LF_1LC0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_1RD0LB_0RA1RE_1RG0RF_1RC0RD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6078_24 : ~halts (TM_from_str "1RB1RA_0LC0RA_---1LD_1RE0LF_1LB1RA_1LG0LD_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_---1RD_1LE0RF_1RB1LA_1RG0RD_0LB1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
