(* CTL7D_1613.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1613) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_00 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1RG_---1LF_0RC1RF_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1LG_---1RF_0LC1LF_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_01 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1RG_---1RF_0RC0RE_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1LG_---1LF_0LC0LE_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_02 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1RG_---1RF_0RC0RE_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1LG_---1LF_0LC0LE_0RG1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_03 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1RG_---1RF_0RC1LC_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1LG_---1LF_0LC1RC_0RC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_04 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1RG_---1RF_0RC1RE_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1LG_---1LF_0LC1LE_0RC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_05 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1RG_---1RF_0RC1RF_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1LG_---1LF_0LC1LF_0RC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_06 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1RE0LE_1LB1RF_0RC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1LE0RE_1RB1LF_0LC0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_07 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA1LD_1LB1RG_1RA1RF_---0RC_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA1RD_1RB1LG_1LA1LF_---0LC_0RG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_08 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RE0LD_1LB0LD_1RB1RF_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LE0RD_1RB0RD_1LB1LF_1LA1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_09 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LC_0RE---_1RF1RA_1LF0LG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RC_0LE---_1LF1LA_1RF0RG_1LD0RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_10 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA1LC_1RB1LD_---1LF_0LG0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA1RC_1LB1RD_---1RF_0RG0RG_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_11 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA1LC_1RB1LD_---1LF_0LG0RE_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA1RC_1LB1RD_---1RF_0RG0LE_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_12 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LD0LB_1RE1LC_1RF1RC_---1RG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1RD0RB_1LE1RC_1LF1LC_---1LG_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_13 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LD0LC_1RA0LG_0RF---_0RG1RA_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1RD0RC_1LA0RG_0LF---_0LG1LA_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_14 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RA0LD_0LE1LF_1RC0RG_1LB1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1LA0RD_0RE1RF_1LC0LG_1RB1LC_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_15 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RA1LD_1RA0LF_0RG0RF_1RC0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1LA1RD_1LA0RF_0LG0LF_1LC0RD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_16 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE1LD_0LC0RF_0RA1LD_1RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1LE1RD_0RC0LF_0LA1RD_1LG0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_17 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1RE1LF_1RA0RG_0LE0LF_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_---0RD_1LE1RF_1LA0LG_0RE0RF_1RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_18 : ~halts (TM_from_str "1RB1RE_1LC0RE_---1LD_1RA1LD_1RA0LF_1RA0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_---1RD_1LA1RD_1LA0RF_1LA0RG_0RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_19 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LC1LD_1LA0LF_0RF0RD_0RB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RC1RD_1RA0RF_0LF0LD_0LB0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_20 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LC1LD_1LA1LC_0RF0RD_0RB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RC1RD_1RA1RC_0LF0LD_0LB0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_21 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LD1LB_0RE0LG_1RF0LB_0LG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RD1RB_0LE0RG_1LF0RB_0RG1LA_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1613_22 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LG1RD_0RG0LA_1LF0RC_---1LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RG1LD_0LG0RA_1RF0LC_---1RC_1LA0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1613_23 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LG1RD_0RG0LB_1LF0RC_1LC---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RG1LD_0LG0RB_1RF0LC_1RC---_1LA0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1613_24 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RD1LC_---1LE_1RA0LF_1RA0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0LD1RC_---1RE_1LA0RF_1LA0RG_0RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
