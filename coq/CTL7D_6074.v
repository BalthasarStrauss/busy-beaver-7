(* CTL7D_6074.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6074) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LA0LD_1RA0LE_0RG0LF_0LF1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RA0RD_1LA0RE_0LG0RF_0RF1RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6074_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE0LD_1RE1LF_1RB---_1LG0LC_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE0RD_1LE1RF_1LB---_1RG0RC_1RA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_02 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0RF_1LE1RC_0LE1RD_1LF0RA_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD0LF_1RE1LC_0RE1LD_1RF0LA_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_03 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RF_1LE0LA_0LF1RE_0RB0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LF_1RE0RA_0RF1LE_0LB0RG_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_04 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RG_0LE0LD_1LF0RA_0RA1LD_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LG_0RE0RD_1RF0LA_0LA1RD_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_05 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RG_0RF1LE_0RD0LF_1RG0LE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LG_0LF1RE_0LD0RF_1LG0RE_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_06 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD0LC_0RA1LE_1LC0RF_---0LB_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD0RC_0LA1RE_1RC0LF_---0RB_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_07 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD---_0LD0LE_1RD1RA_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD---_0RD0RE_1LD1LA_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_08 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RB0LE_1LF0RF_1LE0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1RC0RA_0LB0RE_1RF0LF_1RE0RG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_09 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RB0LE_1LF1RD_1LE1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1RC0RA_0LB0RE_1RF1LD_1RE1RG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_10 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LA0LB_1LG0RE_1RF0LA_1RB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RD_1RA0RB_1RG0LE_1LF0RA_1LB1LE_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LG0LD_0LE0LF_1RF0LC_0RB---_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RG0RD_0RE0RF_1LF0RC_0LB---_0LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB0LD_0LE0LF_0RC1LD_1LA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB0RD_0RE0RF_0LC1RD_1RA0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD0LC_0LE0RF_1LF---_0RB1LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD0RC_0RE0LF_1RF---_0LB1RG_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_0LE0LC_1LF1LD_0RF1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_0RE0RC_1RF1RD_0LF1LG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF0LD_0LE0LC_0RF1LD_0RB1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF0RD_0RE0RC_0LF1RD_0LB1LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_16 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RA1LA_---1RE_1RF0LG_1RB0RC_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_0LA1RA_---1LE_1LF0RG_1LB0LC_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_17 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD0LA_1LE0RC_0LB1LF_1LC1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD0RA_1RE0LC_0RB1RF_1RC1RE_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6074_18 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RB_0RB1RE_1RG1LF_0LA0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LB_0LB1LE_1LG1RF_0RA0LE_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_19 : ~halts (TM_from_str "1RB1LB_0LC---_0LD1LD_0RE1RG_1LB1RF_1RD0RA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC---_0RD1RD_0LE1LG_1RB1LF_1LD0LA_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6074_20 : ~halts (TM_from_str "1RB1LB_0LC---_0LG0LD_0RE0LA_0RF1LF_1RG0RG_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC---_0RG0RD_0LE0RA_0LF1RF_1LG0LG_1RD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_21 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LA1LD_1LA0LF_0RG1RF_1RA1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_0RA1RD_1RA0RF_0LG1LF_1LA1LC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_22 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RC_1LE0LA_0RF0LE_1RF1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD1LC_1RE0RA_0LF0RE_1LF1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_23 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RF_1LE0LA_---1LA_1RD0LG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD1LF_1RE0RA_---1RA_1LD0RG_1LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6074_24 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD1RE_0RE1RC_1RF0LD_1LG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1RD1LE_0LE1LC_1LF0RD_1RG0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
