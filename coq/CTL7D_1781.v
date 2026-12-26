(* CTL7D_1781.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1781) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_00 : ~halts (TM_from_str "1RB1RF_0LC0LF_1LD1LC_1RE1LB_---0RA_1RG0RD_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_1RD1RC_1LE1RB_---0LA_1LG0LD_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_01 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RD1LD_0RE0LA_1RF0LE_1LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_1LD1RD_0LE0RA_1LF0RE_1RG0LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_02 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RD1LD_0RE0LA_1RF1LC_1LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_1LD1RD_0LE0RA_1LF1RC_1RG0LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_03 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RE1LD_0LC1LC_1RF0RC_---1RA_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_1LE1RD_0RC1RC_1LF0LC_---1LA_1LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1781_04 : ~halts (TM_from_str "1RB1RF_0LC0RA_0LD1LD_1LE1LC_1LA0LD_1RG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_0RD1RD_1RE1RC_1RA0RD_1LG0LA_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1781_05 : ~halts (TM_from_str "1RB1RF_0LC0RA_0LD1LD_1LE1LC_1LA0RD_1RG0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_0RD1RD_1RE1RC_1RA0LD_1LG0RG_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_07 : ~halts (TM_from_str "1RB1RF_0LC0RA_0RC1LD_1LE---_0RF0LB_0LB1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_0LC1RD_1RE---_0LF0RB_0RB1RG_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_08 : ~halts (TM_from_str "1RB1RF_0LC0RA_0RF1LD_0LE1LG_1LF1RE_1LA0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_0LF1RD_0RE1RG_1RF1LE_1RA0RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_09 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1LC_0LE0LB_1RA1LF_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1RD1RC_0RE0RB_1LA1RF_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_10 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RA1LD_1LE0LE_1RA0LD_0RB0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1LA1RD_1RE0RE_1LA0RD_0LB0LG_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_11 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RC1LD_0LE0LG_0LF0LD_0RB1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1LC1RD_0RE0RG_0RF0RD_0LB1RE_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_12 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RF0LD_1RE1LC_1LD0RA_---0RG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1LF0RD_1LE1RC_1RD0LA_---0LG_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_13 : ~halts (TM_from_str "1RB1RF_0LC0RB_1LE0RD_1LB1RE_1RA0LB_0RD1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LB_1RE0LD_1RB1LE_1LA0RB_0LD1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1781_14 : ~halts (TM_from_str "1RB1RF_0LC0RB_1LE1LD_0LC1LC_1LA0RC_1RG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LB_1RE1RD_0RC1RC_1RA0LC_1LG0LA_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_15 : ~halts (TM_from_str "1RB1RF_0LC0RC_1LE1LD_1LC1RG_1RA0LD_1LF0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_1RE1RD_1RC1LG_1LA0RD_1RF0LE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_16 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RA0LD_1RE1LC_1RA0RG_0LE1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_1LA0RD_1LE1RC_1LA0LG_0RE1LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_17 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RA1LD_0RE1LG_1LA1LF_0LB0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_1LA1RD_0LE1RG_1RA1RF_0RB0RE_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_18 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE0RD_1LA1LD_1LD---_0RE0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE0LD_1RA1RD_1RD---_0LE0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_19 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1RE0LG_1LE0LA_1RA---_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1LE0RG_1RE0RA_1LA---_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_20 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1RE0LG_1LE0LA_1RA---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1LE0RG_1RE0RA_1LA---_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_21 : ~halts (TM_from_str "1RB1RF_0LC0RD_---0LD_1LE1LF_1RA0LE_0RA0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_---0RD_1RE1RF_1LA0RE_0LA0RG_1RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_22 : ~halts (TM_from_str "1RB1RF_0LC0RD_---0LD_1LE1LF_1RA0LE_0RA0LG_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_---0RD_1RE1RF_1LA0RE_0LA0RG_1LG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1781_23 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LA1LC_1LE0RC_1RC0LG_---0LE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1RA1RC_1RE0LC_1LC0RG_---0RE_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1781_24 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LE0LD_1LC0RA_1RA0LG_0LE0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1RE0RD_1RC0LA_1LA0RG_0RE0LA_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
