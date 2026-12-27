(* CTL7D_5693.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5693) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_00 : ~halts (TM_from_str "1RB---_1LC1LE_1LA0RD_1LB1RD_1RD1LF_1LG0LB_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RA0LD_1RB1LD_1LD1RF_1RG0RB_1LC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_01 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1LD_1LB0LD_1RB0RF_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RA1RD_1RB0RD_1LB0LF_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5693_02 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_1RE1LF_1RB0RG_1LG0LC_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RA0RD_1LE1RF_1LB0LG_1RG0RC_1RE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_03 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_0LE0LC_1RF0RG_1RB0RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LE0RD_0RE0RC_1LF0LG_1LB0LG_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_04 : ~halts (TM_from_str "1RB---_1LC1RG_0RA1LD_1RC1RE_1LF0RD_0RE0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LA1RD_1LC1LE_1RF0LD_0LE0RG_0RF0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_05 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0LG_0RE1RA_1LE1RF_0RB0LC_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0RG_0LE1LA_1RE1LF_0LB0RC_0LF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_06 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RB_1LB0LE_0LF0RA_0LA0LG_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LB_1RB0RE_0RF0LA_0RA0RG_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_07 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RC_0LF1LB_0RE0RD_1RB1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LC_0RF1RB_0LE0LD_1LB1RG_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_08 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RG_1LE0RC_1LD0LF_1LA1RB_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LG_1RE0LC_1RD0RF_1RA1LB_0LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_09 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0RC0LE_0RD1LF_0LA0LB_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LF_0LC0RE_0LD1RF_0RA0RB_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_10 : ~halts (TM_from_str "1RB---_1RC0RA_0LC1LD_1RA0LE_1LF0RA_1RD0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RC1RD_1LA0RE_1RF0LA_1LD0RG_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_11 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LE_1LC0LG_0LF1LC_0RG1LE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RE_1RC0RG_0RF1RC_0LG1RE_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_12 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RE_1LA1RC_1LF1RE_1LC1LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LE_1RA1LC_1RF1LE_1RC1RG_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_13 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RD_1LD0RB_1RF0RC_0LF1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LD_1RD0LB_1LF0LC_0RF1RG_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LA_0LD1RE_0RC0RF_1LF0RB_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RA_0RD1LE_0LC0LF_1RF0LB_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_15 : ~halts (TM_from_str "1RB---_1RC1LG_0LD1RF_1LA0RE_0RF1LE_0RG0LE_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0RD1LF_1RA0LE_0LF1RE_0LG0RE_1RC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_16 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1LG_0RE0LB_1LF1RE_0LA1LD_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD1RG_0LE0RB_1RF1LE_0RA1RD_0RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_17 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LF0RD_1RE1RB_0RC1LC_1LE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LB_1RF0LD_1LE1LB_0LC1RC_1RE1RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5693_18 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RF_1LE1LC_1RD0LA_0RB1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0RD1LF_1RE1RC_1LD0RA_0LB1LE_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5693_19 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA0RE_0RC1RG_1RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA0LE_0LC1LG_1LA1LF_---0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_20 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA1LA_1LE1RE_1RF0RG_0RB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA1RA_1RE1LE_1LF0LG_0LB0RD_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_21 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LG0LD_1LA1RE_1RB0RF_1LB1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RG0RD_1RA1LE_1LB0LF_1RB1LB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_22 : ~halts (TM_from_str "1RB0LA_1LC1RF_---1LD_1LE0RG_0RB0LD_0RA1RB_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_---1RD_1RE0LG_0LB0RD_0LA1LB_1RB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5693_23 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1LB_1RA0RE_1LF1RE_0RF1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1RB_1LA0LE_1RF1LE_0LF1LD_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5693_24 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD---_1LF0RE_1RA1RD_0RB0LG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD---_1RF0LE_1LA1LD_0LB0RG_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
