(* CTL7D_6225.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6225) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_00 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RA0LD_1LE1LA_0RD0LF_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0LA0RD_1RE1RA_0LD0RF_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RB0LD_0LE---_1LF1RE_1LA1LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LB0RD_0RE---_1RF1LE_1RA1RG_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RF0LD_0RD1LA_1RB1RG_0RB1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1LF0RD_0LD1RA_1LB1LG_0LB1LA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_03 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD---_0LD1RA_1LE1RF_1LG1LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD---_0RD1LA_1RE1LF_1RG1RA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6225_04 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD1LG_1RE0RD_1RF---_1RG0RA_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD1RG_1LE0LD_1LF---_1LG0LA_1RC0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF1LD_1LE---_0LC0RB_1LG0RA_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RF1RD_1RE---_0RC0LB_1RG0LA_1LE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_06 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RC_1LB1LE_1LF0RG_1RB---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LC_1RB1RE_1RF0LG_1LB---_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_0LD1RA_0RB1RF_0LG0LB_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_0RD1LA_0LB1LF_0RG0RB_0LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_08 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_0LA1LF_0RB1LG_0RA0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RB1LC_0RA1RF_0LB1RG_0LA0RB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_09 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RB_0LD1LE_0LB0LG_1RB0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LB_0RD1RE_0RB0RG_1LB0RA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_10 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RB_0LD1LE_0LB0RC_0LA0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LB_0RD1RE_0RB0LC_0RA0RG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD0RD_1LE1RE_1LF0RD_---1LG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0RD0LD_1RE1LE_1RF0LD_---1RG_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD1LF_1LE---_0LF0RE_0RB1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD1RF_1RE---_0RF0LE_0LB1RG_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6225_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RC_1LA0LG_0RA0LA_0LE1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1LC_1RA0RG_0LA0RA_0RE1LA_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_14 : ~halts (TM_from_str "1RB0LE_1LC---_1LC0LD_1RE0LG_1RF1LC_1RA0RF_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RC0RD_1LE0RG_1LF1RC_1LA0LF_0RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_15 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0LD1RA_1LF1RE_0RG0RB_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_0RD1LA_1RF1LE_0LG0LB_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_16 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA1LA_0LC0RE_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA1RA_0RC0LE_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_17 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RD0LB_1LA0RE_1LB1RD_0LG---_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LD0RB_1RA0LE_1RB1LD_0RG---_1LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_18 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE1LD_0LB0RD_1LA1RC_---1LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE1RD_0RB0LD_1RA1LC_---1RG_1LF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_19 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD1RC_0LG0RE_1LA0RE_---0RB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD1LC_0RG0LE_1RA0LE_---0LB_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6225_20 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0RE_1RG0LC_1RF---_1LA0RD_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0RD0LE_1LG0RC_1LF---_1RA0LD_1RD1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6225_21 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1RC_1LE1LB_0LA0LF_0RD0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1LC_1RE1RB_0RA0RF_0LD0RE_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_22 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RE1LD_1LE0LD_0LF0RA_1RD1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_0LE1RD_1RE0RD_0RF0LA_1LD1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_23 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA---_0RE0RD_1RF0LF_1LF1LG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA---_0LE0LD_1LF0RF_1RF1RG_1LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6225_24 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD---_0LD0LE_1RF1LE_1RA0RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD---_0RD0RE_1LF1RE_1LA0LG_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
