(* CTL7D_1760.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1760) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_00 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LF1RD_1LE0LG_0LF1LD_1RA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0LC_1RF1LD_1RE0RG_0RF1RD_1LA0RC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_01 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0LE0LE_1LC0LG_1RC0RE_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_0RE0RE_1RC0RG_1LC0LE_1RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_02 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RE0LD_1LB1LG_1RA1LE_0RE1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LE0RD_1RB1RG_1LA1RE_0LE1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_03 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LD1LC_0RE1RF_1RE0RA_1LF0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RD1RC_0LE1LF_1LE0LA_1RF0RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_04 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LE0LD_0LB0LE_1RF1LF_1RA0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0RE0RD_0RB0RE_1LF1RF_1LA0RC_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LA0LD_1LE1LG_1RB1LC_1RB0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RA0RD_1RE1RG_1LB1RC_1LB0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1760_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RB1LD_1LE---_0LC0LG_1LA0LE_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LB1RD_1RE---_0RC0RG_1RA0RE_1LG1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1760_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0RB_1LE1RA_0LB0LE_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA0LB_1RE1LA_0RB0RE_---0LG_0LE1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE1LD_1RE0RG_1RA0LA_0LE---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE1RD_1LE0LG_1LA0RA_0RE---_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_09 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LA1LD_1LE0LC_0RB1LG_1LC1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RA1RD_1RE0RC_0LB1RG_1RC1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_10 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LD0LC_0LE0LA_1LF1RA_1RG---_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RD0RC_0RE0RA_1RF1LA_1LG---_1RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_11 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE1LD_1LB---_1LF0LC_1RB0LB_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RE1RD_1RB---_1RF0RC_1LB0RB_0LF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD1LB_---1RE_1LF0RA_1LG1LC_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LD1RB_---1LE_1RF0LA_1RG1RC_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_13 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0LB_0RA1LA_1LG1RA_1RA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0RB_0LA1RA_1RG1LA_1LA0RE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1LE1LE_1LF0LC_1LA1RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1RE1RE_1RF0RC_1RA1LG_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE0LG_1RB0LD_1RE---_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE0RG_1LB0RD_1LE---_0RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_16 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LG1LD_0LE1RF_1RF1LB_0RA0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RG1RD_0RE1LF_1LF1RB_0LA0RC_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_17 : ~halts (TM_from_str "1RB0RF_1RC---_0LD0LC_1RD1LE_1LC1RA_1LC1RG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0RD0RC_1LD1RE_1RC1LA_1RC1LG_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_18 : ~halts (TM_from_str "1RB0RF_1RC---_0LD1LC_0LF1LE_0LD0LE_1RF0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0RD1RC_0RF1RE_0RD0RE_1LF0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_19 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD---_1LE0RA_1LF0LB_0LG0LE_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_0LD---_1RE0LA_1RF0RB_0RG0RE_1LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_20 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD0LB_1RE0LC_0RA1RE_1RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RD0RB_1LE0RC_0LA1LE_1LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_21 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LA_1RE1RF_1LB0LB_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RA_1LE1LF_1RB0RB_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_22 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LA_1RE1RF_1LB0LB_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RA_1LE1LF_1RB0RB_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_23 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RA_1LF0LE_---1LC_0LG1LF_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LA_1RF0RE_---1RC_0RG1RF_1LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1760_24 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD0RG_1RE1RB_1LA0RD_0LA1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1LD0LG_1LE1LB_1RA0LD_0RA1RE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
