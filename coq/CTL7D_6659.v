(* CTL7D_6659.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6659) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_00 : ~halts (TM_from_str "1RB0LB_1RC0LA_1LD1RC_0RF1RE_1LC0RD_1LG1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1RD1LC_0LF1LE_1RC0LD_1RG1LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_01 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RB_---1LA_0RG1LF_1LG1RG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD0LB_---1RA_0LG1RF_1RG1LG_1RB1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_02 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RB_1LF1LA_0RF1LD_1LB0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD0LB_1RF1RA_0LF1RD_1RB0RG_---1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_03 : ~halts (TM_from_str "1RB0LB_1RC0LF_0RD0RE_1LB---_1LD1RG_0RE0LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_0LD0LE_1RB---_1RD1LG_0LE0RC_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6659_04 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_1LE0RE_1RF0RA_1RB0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_1RE0LE_1LF0LA_1LB0LE_0RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_05 : ~halts (TM_from_str "1RB0LC_1LC0LF_1LA0LD_1RE0RA_1LD0LB_1RG0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_1RA0RD_1LE0LA_1RD0RB_1LG0LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_06 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LA0RD_0LG0LE_1RF---_1RG1RB_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LC_0RA0LD_0RG0RE_1LF---_1LG1LB_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_07 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1LC_0RE1RA_1RG0RF_1RA1RE_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1RC_0LE1LA_1LG0LF_1LA1LE_1RF1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_08 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0LD_1LE1RE_0LG0LF_1RG0RA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD0RD_1RE1LE_0RG0RF_1LG0LA_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6659_09 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RE_1LA0LC_1RF1RD_0LA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LE_1RA0RC_1LF1LD_0RA1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RG_1LF1LE_0RE1LD_1RG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_0RA0LG_1RF1RE_0LE1RD_1LG1RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_11 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0RE_1LA0LA_1RB0RF_1LB0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1LD0LE_1RA0RA_1LB0LF_1RB0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0RE_1LA0LA_1RB0RF_1LB0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1LD0LE_1RA0RA_1LB0LF_1RB0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_1RA0LB_1LD0RF_0RB1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_1LA0RB_1RD0LF_0LB1LB_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6659_14 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LD1LC_0RA1RB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0RD1RC_0LA1LB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_15 : ~halts (TM_from_str "1RB0LE_0RC0RD_0RD1LE_0LE1RF_1LC0LA_0RD0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_0LD1RE_0RE1LF_1RC0RA_0LD0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_16 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE1RE_0LA0RD_1RB---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LF_1RE1LE_0RA0LD_1LB---_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_17 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_1LE1RE_0LA0RD_1RB---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LF_1RE1LE_0RA0LD_1LB---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_18 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RF_0RE0RG_1LF1RF_0LA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LF_0LE0LG_1RF1LF_0RA0LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_19 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RF_1LE0LG_0LA1RF_0RB1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1LF_1RE0RG_0RA1LF_0LB1LC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_20 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RA0LD_0LE1LB_1LA1RE_0RC0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_0LA0RD_0RE1RB_1RA1LE_0LC0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6659_21 : ~halts (TM_from_str "1RB0LG_0LC0LA_0RF0LD_1LE1RF_1LB0LF_1RD0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_0LF0RD_1RE1LF_1RB0RF_1LD0LC_0RE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6659_22 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD1RC_1RE0RB_1LF---_1RA1LF_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1LD1LC_1LE0LB_1RF---_1LA1RF_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6659_23 : ~halts (TM_from_str "1RB0LG_1LC1LC_---0LD_1LE0RF_1RF0LE_1LA0RD_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RC_---0RD_1RE0LF_1LF0RE_1RA0LD_1LG1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6659_24 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LE_1RA0LC_0LC1LF_1LE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RE_1LA0RC_0RC1RF_1RE1RG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
