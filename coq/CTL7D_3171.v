(* CTL7D_3171.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3171) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_00 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0RB_1LD1LE_0LA0LF_1LC---_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0LB_1RD1RE_0RA0RF_1RC---_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_01 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LC1RD_1RE0RD_1LB0LA_1LE---_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1RC1LD_1LE0LD_1RB0RA_1RE---_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_02 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RB_1LE0RE_1RF1LG_---1LA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LB_1RE0LE_1LF1RG_---1RA_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_03 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA1LA_0RF1RE_---1RD_1RC0RG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA1RA_0LF1LE_---1LD_1LC0LG_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_04 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_05 : ~halts (TM_from_str "1RB1LG_0RC1RG_1LD---_1LE1RG_0LF0LE_1RF1LD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1RD---_1RE1LG_0RF0RE_1LF1RD_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_06 : ~halts (TM_from_str "1RB1LG_1LC0LD_---1LD_1RE1RA_0RF1LB_0RB1LD_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_---1RD_1LE1LA_0LF1RB_0LB1RD_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_07 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1LC0LE_0LA0RF_1LE0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1RC0RE_0RA0LF_1RE0LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD1LB_1LE0LG_1LF0RA_0RA0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD1RB_1RE0RG_1RF0LA_0LA0RB_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_09 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RE0RD_0LC1LE_1LA0LD_1RE0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_0LE0LD_0RC1RE_1RA0RD_1LE0LE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_10 : ~halts (TM_from_str "1RB1LG_1RC0LA_1RD0LB_1LE0RC_0RF1LE_---1LB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1LD0RB_1RE0LC_0LF1RE_---1RB_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3171_11 : ~halts (TM_from_str "1RB1LG_1RC0LD_0LD0RB_1LB0LE_1RF1LF_1RB0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_0RD0LB_1RB0RE_1LF1RF_1LB0RA_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_12 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD1RG_1LE0RD_0LF0LA_1LB---_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD1LG_1RE0LD_0RF0RA_1RB---_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_13 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_1RF0LC_0RC1RD_---1RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_1LF0RC_0LC1LD_---1LG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_14 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LB0LE_0RC1LB_1LA1RF_0RD1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_0RB0RE_0LC1RB_1RA1LF_0LD1LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_15 : ~halts (TM_from_str "1RB1LG_1RC1RA_0LD1LC_1LA0LE_---1LF_1LA0RC_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_0RD1RC_1RA0RE_---1RF_1RA0LC_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_16 : ~halts (TM_from_str "1RB1LG_1RC1RB_1RD0LG_1RE0RC_1RF1LB_1LD---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1LD0RG_1LE0LC_1LF1RB_1RD---_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_17 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD0LC_---1RE_1LF1LE_1RA0LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LG_1RD0RC_---1LE_1RF1RE_1LA0RF_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3171_18 : ~halts (TM_from_str "1RB1RA_0LC0RE_0LD1LC_1RA1LG_1LB0RF_0RA1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_0RD1RC_1LA1RG_1RB0LF_0LA1RC_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_19 : ~halts (TM_from_str "1RB1RA_0RC0LD_1RD1RE_1LB1LF_0RA1RE_0LG1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1LD1LE_1RB1RF_0LA1LE_0RG1RD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3171_20 : ~halts (TM_from_str "1RB1RA_0RC1LG_1RD0LE_1LC---_1LF0LG_0RA1LE_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RG_1LD0RE_1RC---_1RF0RG_0LA1RE_1RC1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_21 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD1LE_1LE0LE_1RF0LD_0RA0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD1RE_1RE0RE_1LF0RD_0LA0LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_22 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE0LD_0LB0RD_0RA1LG_1RA1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE0RD_0RB0LD_0LA1RG_1LA1LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_1LE1LG_1RA0LF_---0LB_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB0RD_1RE1RG_1LA0RF_---0RB_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3171_24 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1LA0LC_1RF0RG_1LA1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1RA0RC_1LF0LG_1RA1LB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
