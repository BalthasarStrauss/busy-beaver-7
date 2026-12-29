(* CTL7D_6321.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6321) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_00 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD1RB_0LE0RG_1LF---_0LB0RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0LD1LB_0RE0LG_1RF---_0RB0LF_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1RE_1RF1RB_0RA0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC1LE_1LF1LB_0LA0RG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RE0LD_1LA1LA_1RB0RE_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LE0RD_1RA1RA_1LB0LE_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RB0LD_0RC0LC_1RA---_1RA0LG_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LB0RD_0LC0RC_1LA---_1LA0RG_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE1RB_0RB1RB_0LE1LF_1LA1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE1LB_0LB1LB_0RE1RF_1RA1LD_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_05 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LF_1LE0RG_1LF0LE_0RD0LD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1RF_1RE0LG_1RF0RE_0LD0RD_1LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_06 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD---_0RE0RB_1RF1LC_1LA0RB_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD---_0LE0LB_1LF1RC_1RA0LB_0RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_07 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LE_1LE0LG_1LA1LF_0LC0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RE_1RE0RG_1RA1RF_0RC0RC_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6321_08 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_0LE---_0LC0RC_1RF0RA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RF0RD_0RE---_0RC0LC_1LF0LA_0LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_09 : ~halts (TM_from_str "1RB0RB_0LC0LD_---1LA_1RF1LE_0RB0LB_1RG0LD_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RD_---1RA_1LF1RE_0LB0RB_1LG0RD_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_10 : ~halts (TM_from_str "1RB0RC_0LC1RE_0LF1LD_0RB0LB_1LB0RE_1LA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_0RF1RD_0LB0RB_1RB0LE_1RA1RG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_11 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1RA_1LA0LE_1LG0LD_1RA---_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD1LA_1RA0RE_1RG0RD_1LA---_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_12 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LF0RD_1LE1LB_1LC1RA_0RG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RF0LD_1RE1RB_1RC1LA_0LG0RA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_13 : ~halts (TM_from_str "1RB0RE_0RC0RB_0RD0LG_1LE0RF_0LE1RD_1LA---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_0LD0RG_1RE0LF_0RE1LD_1RA---_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6321_14 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RA0LD_1RC0LG_1RF---_0LB0LB_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1LA0RD_1LC0RG_1LF---_0RB0RB_0LC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6321_15 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LB_1LE0LF_1RA1LF_0RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RB_1RE0RF_1LA1RF_0LA0RG_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_16 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD0LG_1LE1RC_---0LF_1LA1LG_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD0RG_1RE1LC_---0RF_1RA1RG_0LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_17 : ~halts (TM_from_str "1RB0RF_0LC0LE_---0RD_1LE0RA_1RA1LG_1RD0LG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RE_---0LD_1RE0LA_1LA1RG_1LD0RG_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_18 : ~halts (TM_from_str "1RB0RF_0RC1LE_0RD---_0RE0RB_0RF1LA_1LG0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_0LD---_0LE0LB_0LF1RA_1RG0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_19 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RD0LD_1LE0LC_1LF0RG_1RA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LD0RD_1RE0RC_1RF0LG_1LA1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_20 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG0RA_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG0LA_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_21 : ~halts (TM_from_str "1RB0RG_0RC0RB_0RD0LF_1LE---_0LE1RA_1LF0RA_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_0LD0RF_1RE---_0RE1LA_1RF0LA_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_22 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0RE0LB_---1RF_1LF1LB_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_0LE0RB_---1LF_1RF1RB_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_23 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1RB_1RE0LE_0RC1LF_0RC0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1LB_1LE0RE_0LC1RF_0LC0RD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6321_24 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD0LA_1LE0RC_1LF1LE_0LB0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD0RA_1RE0LC_1RF1RE_0RB0LD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
