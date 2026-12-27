(* CTL7D_3613.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3613) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3613_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1RA_1LC1LE_1RF0LA_1LD0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1LA_1RC1RE_1LF0RA_1RD0LC_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_01 : ~halts (TM_from_str "1RB0LD_1LC0RG_---1RA_1RF1LE_0LD1LD_0RA0RD_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_---1LA_1LF1RE_0RD1RD_0LA0LD_1LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_02 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LD0LC_0LE1RA_1RF1LB_0RD---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_0RD0RC_0RE1LA_1LF1RB_0LD---_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_03 : ~halts (TM_from_str "1RB0LD_1LC1LA_---1RB_1RE1LB_1LF0RG_1LD0LF_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RA_---1LB_1LE1RB_1RF0LG_1RD0RF_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_04 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RD0RA_1LE1LE_1RF1LA_---1RG_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RD_1LD0LA_1RE1RE_1LF1RA_---1LG_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_05 : ~halts (TM_from_str "1RB0LD_1LC1LF_1LD0LB_0RE0LF_1RE0RA_1LB1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RF_1RD0RB_0LE0RF_1LE0LA_1RB1LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_06 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LD0LC_1RE1LD_0RA1RF_0RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0RD0RC_1LE1RD_0LA1LF_0LG0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_07 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LB0RD_1LA1LD_1LF0RC_---0RG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RB0LD_1RA1RD_1RF0LC_---0LG_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_08 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1LD_1LE0RG_1LF1LA_0LA1RA_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0LD1RD_1RE0LG_1RF1RA_0RA1LA_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_09 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RG_1RE0LA_1RF0LF_1LG1RB_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LG_1LE0RA_1LF0RF_1RG1LB_0RG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_10 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RE_1RA0LA_1RF0RG_1RB1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD0LE_1LA0RA_1LF0LG_1LB1LC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA1RG_1LA0RE_1LF---_0LA1RD_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA1LG_1RA0LE_1RF---_0RA1LD_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LA0LE_1LD1LD_1RG---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1RA0RE_1RD1RD_1LG---_1LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_1LA0LE_1LF---_0RG0LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LG_1RA0RE_1RF---_0LG0RG_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_0RF0RG_1RA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_0LF0LG_1LA0RF_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_15 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF---_1RA1RG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF---_1LA1LG_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_16 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF0RA_1RG0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF0LA_1LG0LD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_17 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LF_1LA0LE_0LG1LD_1LB0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1RF_1RA0RE_0RG1RD_1RB0RG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_18 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RA_1LF1LE_0LA1RG_1RB0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LA_1RF1RE_0RA1LG_1LB0RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_19 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LE_---1LB_0LF1RA_0LG1LF_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RE_---1RB_0RF1LA_0RG1RF_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_20 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RF_1LA0LA_1LE1RB_1RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LF_1RA0RA_1RE1LB_1LE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3613_21 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD0RD_1LA0LA_1RA1RF_0RG---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1LD0LD_1RA0RA_1LA1LF_0LG---_1LB0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_22 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LC_---1LE_0LF0LB_1RA0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RC_---1RE_0RF0RB_1LA0RG_1RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_23 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0RA_0LE0RG_1LA1LE_0RA1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD0LA_0RE0LG_1RA1RE_0LA1LC_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3613_24 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0RF_1LE---_1LB1LF_1LG0RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1LD0LF_1RE---_1RB1RF_1RG0LG_0LA1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
