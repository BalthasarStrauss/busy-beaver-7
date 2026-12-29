(* CTL7D_6444.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6444) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6444_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_---0RD_1RE1RD_1LF1LA_0RD0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_---0LD_1LE1LD_1RF1RA_0LD0RG_0RA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6444_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0RD_1RE1RD_1LF1LA_0RD0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_---0LD_1LE1LD_1RF1RA_0LD0RG_0RA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_02 : ~halts (TM_from_str "1RB0LB_1RC1LA_0LD1RE_1RC1LD_0RG1RF_1LF1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_0RD1LE_1LC1RD_0LG1LF_1RF1RB_---0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_03 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RD_0LD1RE_1RF---_0RB0RF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1LD_0RD1LE_1LF---_0LB0LF_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6444_04 : ~halts (TM_from_str "1RB0LC_1LB1RA_---0RD_1LE1LA_0RF0LG_1RD1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_---0LD_1RE1RA_0LF0RG_1LD1LF_0RA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6444_05 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RE1LE_1LG0RF_0RB0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1LE1RE_1RG0LF_0LB0LF_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0LD_1RE1LF_0RB0RE_0LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0RD_1LE1RF_0LB0LE_0RA0RG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1RD_0LE1LD_0RA1LB_0RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1LD_0RE1RD_0LA1RB_0LA1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_08 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LF1LD_0LE0RA_1RC1LB_---1RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RF1RD_0RE0LA_1LC1RB_---1LA_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_09 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RD1LD_0LB1LE_0RF0RA_---1RE_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_0LD1RD_0RB1RE_0LF0LA_---1LE_0RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_0LD1RA_0RB1RF_0LG0LB_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_0RD1LA_0LB1LF_0RG0RB_1RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_11 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_1LB1LE_1RC1LG_1RC0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_1RB1RE_1LC1RG_1LC0LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_12 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LC0LD_0LD1RA_0RF0RE_1RG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RC0RD_0RD1LA_0LF0LE_1LG0RC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RG_1RA0LE_1LF1LD_0RC1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LG_1LA0RE_1RF1RD_0LC1RD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_14 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LC1LD_1LE0RB_1RA1LF_0LA0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RC1RD_1RE0LB_1LA1RF_0RA0RG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_15 : ~halts (TM_from_str "1RB0LE_0LC0RD_0RA0RD_1LE1RD_0LC1LF_1LG1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_0LA0LD_1RE1LD_0RC1RF_1RG1RA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_16 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG0RD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG0LD_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_17 : ~halts (TM_from_str "1RB0LE_0RC0LF_0RD0RG_1LE1RC_0LB0LE_1RD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_0LD0LG_1RE1LC_0RB0RE_1LD0RA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_18 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RG_1LA1RF_0LD0RA_0LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LG_1RA1LF_0RD0LA_0RA0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_19 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RF_0LD1LE_0LB0RC_0LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LF_0RD1RE_0RB0LC_0RA0RG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_20 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_0LG0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LA0RD_1RA1RF_0RC0LA_0RG0LF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_21 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RE0LD_0RC0LC_1RA0LF_1RE1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LE0RD_0LC0RC_1LA0RF_1LE1RA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_22 : ~halts (TM_from_str "1RB0LE_1LC1LD_1LA0RD_1LG1RC_0LF---_0RF1RD_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_1RA0LD_1RG1LC_0RF---_0LF1LD_1RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_23 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_1RA0RE_---1RD_1LG1LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LD0RC_1LA0LE_---1LD_1RG1RF_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6444_24 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD0RD_1LE1RE_1LF0LC_0RC1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD0LD_1RE1LE_1RF0RC_0LC1RA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
