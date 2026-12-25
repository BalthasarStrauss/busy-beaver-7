(* CTL7D_827.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 827) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_00 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LB0RD_1LE1RF_1LD0LA_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RB0LD_1RE1LF_1RD0RA_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_01 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RE_0LA1RF_0LA1LF_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LE_0RA1LF_0RA1RF_1LG0RA_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_02 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RE_0LA1RF_0LB1LF_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LE_0RA1LF_0RB1RF_1LG0RA_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_827_03 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RE_0LA1RF_1LA1LF_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LE_0RA1LF_1RA1RF_1LG0RA_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_827_04 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RE_0LA1RF_1RA1LF_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LE_0RA1LF_1LA1RF_1LG0RA_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_05 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD1RB_0LE1LF_---1RC_0LA0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD1LB_0RE1RF_---1LC_0RA0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_827_06 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD1RD_1RE0RG_---1LF_1RD0LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD1LD_1LE0LG_---1RF_1LD0RA_0RA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_07 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD1RG_0LA1RF_---1LF_1RG0LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD1LG_0RA1LF_---1RF_1LG0RA_0LE0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_08 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD---_0RE0RG_1LA0LF_0LA0LE_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD---_0LE0LG_1RA0RF_0RA0RE_1LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_09 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LA_1LA0RC_---1LF_0RC0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RA_1RA0LC_---1RF_0LC0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_10 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LD_0RE0LG_1LF1RD_1RA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RD_0LE0RG_1RF1LD_1LA0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_11 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LF_0LE1LA_1LC1RF_0RE1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RF_0RE1RA_1RC1LF_0LE1RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_12 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LF_0RE1LA_1LC1RF_0RE1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RF_0LE1RA_1RC1LF_0LE1RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_13 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LF_1LA0RG_---1LC_1LA0LE_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RF_1RA0LG_---1RC_1RA0RE_0RB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_14 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0RG_0RE---_1LF0LA_1RA0LE_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0LG_0LE---_1RF0RA_1LA0RE_0RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_15 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1LF_1LA0RC_---1LF_1RD0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD1RF_1RA0LC_---1RF_1LD0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_16 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1LF_1RE---_0LF1RG_1RA0LC_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD1RF_1LE---_0RF1LG_1LA0RC_0LE1LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_17 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0LA_1LE1LB_1LA0LF_---1LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_0LD0RA_1RE1RB_1RA0RF_---1RG_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_18 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0LA_1RE1RG_0LA0LB_---1LC_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_0LD0RA_1LE1LG_0RA0RB_---1RC_1RB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_19 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0RB_1LD1LE_0LA0LG_1RB0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_0LD0LB_1RD1RE_0RA0RG_1LB0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_20 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD1LC_1LE0LA_1LA0LF_---1LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_0LD1RC_1RE0RA_1RA0RF_---1RG_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_21 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LD0RE_1LC---_1LA0RB_1RC0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1RD0LE_1RC---_1RA0LB_1LC0RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_22 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LD0RE_1LC---_1LA0RB_1RC0LG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1RD0LE_1RC---_1RA0LB_1LC0RG_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_23 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LD0RE_1LC---_1RG0RB_1RC0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1RD0LE_1RC---_1LG0LB_1LC0RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_827_24 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LD0RE_1LC---_1RG0RB_1RC0LG_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1RD0LE_1RC---_1LG0LB_1LC0RG_0RA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
