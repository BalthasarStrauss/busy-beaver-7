(* CTL7D_4182.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4182) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4182_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD1RF_1LE0LA_0LA0LD_1RB---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1LD1LF_1RE0RA_0RA0RD_1LB---_1LG0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_01 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0RA_1LE0LE_---1LF_1RC1LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0LA_1RE0RE_---1RF_1LC1RD_0RA1RG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_02 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RA1RD_0LE1LD_0RF0LA_1LB0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1LA1LD_0RE1RD_0LF0RA_1RB0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_03 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LC_1RB1RE_1LD0LF_---1LA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RC_1LB1LE_1RD0RF_---1RA_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4182_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_1LB1LA_1RC0LB_0RC0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_1RB1RA_1LC0RB_0LC0LD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_05 : ~halts (TM_from_str "1RB1LG_1LC1RC_1RF1LD_0LE1LC_1RA0LA_1LB0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_1LF1RD_0RE1RC_1LA0RA_1RB0LB_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_06 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LC1LD_1LA0RF_---1RC_0RE1RD_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RC1RD_1RA0LF_---1LC_0LE1LD_0RA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_07 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LA_0RE0RC_1LF0RF_0LA0RA_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RA_0LE0LC_1RF0LF_0RA0LA_1RE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_08 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1LD_1LE0RF_1LF---_0LB1LG_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RC_0LD1RD_1RE0LF_1RF---_0RB1RG_0RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LA_0LE1LB_0LF1LE_1RB---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0RA_0RE1RB_0RF1RE_1LB---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_10 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LE_1LE0LE_1RA0LF_0LD0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RE_1RE0RE_1LA0RF_0RD0RB_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4182_11 : ~halts (TM_from_str "1RB1LG_1RC1RB_0LD0RA_1LE1RD_1RC1LF_---1LA_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_0RD0LA_1RE1LD_1LC1RF_---1RA_0RA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_12 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RC_0LF1LE_1RA0LA_0RB0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LC_0RF1RE_1LA0RA_0LB0RD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_13 : ~halts (TM_from_str "1RB1RA_0LC0LE_1RF1LD_0RE1LC_1RC1LB_1RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RE_1LF1RD_0LE1RC_1LC1RB_1LG0LC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_14 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LA1LD_1RE0LF_1RC1LE_0LG0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RA1RD_1LE0RF_1LC1RE_0RG0RC_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_15 : ~halts (TM_from_str "1RB1RA_0LC1RG_1LE0LD_1LC0RE_0RA0RF_1LD1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LG_1RE0RD_1RC0LE_0LA0LF_1RD1RF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_16 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1LF_1LE1RG_0RA0LC_0LD1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1LD1RF_1RE1LG_0LA0RC_0RD1RD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_17 : ~halts (TM_from_str "1RB1RA_0RC1RD_1RD---_0LE0LF_1RF1LE_0RG1LD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_1LD---_0RE0RF_1LF1RE_0LG1RD_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_18 : ~halts (TM_from_str "1RB1RA_1LC0LB_0RE0LD_0LC0LA_0RF1RG_1RA0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_0LE0RD_0RC0RA_0LF1LG_1LA0RG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_19 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RA1LB_1LB0RE_1RF1RG_1RD1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LA1RB_1RB0LE_1LF1LG_1LD1LB_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LA1LD_1LE0LC_1RF1RC_---1LG_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RA1RD_1RE0RC_1LF1LC_---1RG_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_21 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1RA0LC_0RF1RG_0LC1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1LA0RC_0LF1LG_0RC1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_22 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1LD_0RE1LF_0LB1LF_0RA1LG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_---1RD_0LE1RF_0RB1RF_0LA1RG_0RF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_23 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LA1LD_1RE1LF_0LD0RA_0LC0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RA1RD_1LE1RF_0RD0LA_0RC0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4182_24 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RB0LD_1RC0LC_0RF1RG_1RA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LB0RD_1LC0RC_0LF1LG_1LA1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
