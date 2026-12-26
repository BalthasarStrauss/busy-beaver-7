(* CTL7D_1702.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1702) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD1LB_1LE1LG_1RF0LB_0LA1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1RD1RB_1RE1RG_1LF0RB_0RA1LF_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_01 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RE0LD_0LC1LC_0RC1RF_1RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1LE0RD_0RC1RC_0LC1LF_1LG---_1LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE0LA_1LF1RF_1LG0LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE0RA_1RF1LF_1RG0RC_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1702_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LG0LD_1LE1LF_1RA1LC_1LD0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RG0RD_1RE1RF_1LA1RC_1RD0RF_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LB_1LA0LF_1LG1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RE0RD_1RC0RB_1RA0RF_1RG1LC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LD_1RE0LC_1RB0RD_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RD_1LE0RC_1LB0LD_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD1RD_0LE0RC_1RF0LC_0LA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD1LD_0RE0LC_1LF0RC_0RA0RC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_07 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD0RB_1LE1RF_1LB0LB_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_1LD0LB_1RE1LF_1RB0RB_0LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_08 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD1LA_0LE1LD_1RA---_1LF0RG_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_0RD1RA_0RE1RD_1LA---_1RF0LG_0RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_09 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_10 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD1RF_1LE0LE_1RB0LD_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD1LF_1RE0RE_1LB0RD_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_11 : ~halts (TM_from_str "1RB0RB_0LC1LB_1RD0LD_0RE0LF_1LA0RB_1LG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RB_1LD0RD_0LE0RF_1RA0LB_1RG1LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_12 : ~halts (TM_from_str "1RB0RB_0LC1RA_1LE1LD_1RA1LF_---1LD_1LD0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LA_1RE1RD_1LA1RF_---1RD_1RD0RG_0LB0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_13 : ~halts (TM_from_str "1RB0RB_0LC1RG_0LA1LD_1LE0RA_0RF0LA_1RD1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LG_0RA1RD_1RE0LA_0LF0RA_1LD1LB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_14 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LB1RD_1RE0RD_0LB0LG_1LE1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RB1LD_1LE0LD_0RB0RG_1RE1RA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_15 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD---_1RE0RD_0LB0LE_1LE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD---_1LE0LD_0RB0RE_1RE1RG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_16 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LD_0RE0LG_1LA1RD_0LC1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RD_0LE0RG_1RA1LD_0RC1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_17 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD1LC_1RE0LE_0RF0LG_1LA0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD1RC_1LE0RE_0LF0RG_1RA0LC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_18 : ~halts (TM_from_str "1RB0RB_1LB0LC_1RA1RD_1RE---_1RC1LF_1RG0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0RC_1LA1LD_1LE---_1LC1RF_1LG0RG_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_19 : ~halts (TM_from_str "1RB0RB_1LB0RC_1RA0LD_1LE1LG_1LC0LF_0LA1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0LC_1LA0RD_1RE1RG_1RC0RF_0RA1RD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_20 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LA0LD_0RE1RE_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RA0RD_0LE1LE_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_21 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LA0LD_1RE0LE_0RF1LG_1LC1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_0RA0RD_1LE0RE_0LF1RG_1RC1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_22 : ~halts (TM_from_str "1RB0RB_1LC0RC_0RE0LD_0LB---_1LF1RE_0LA1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_0LE0RD_0RB---_1RF1LE_0RA1RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_23 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_1LE1LD_1LF0LG_1RG---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_1RE1RD_1RF0RG_1LG---_1RA1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1702_24 : ~halts (TM_from_str "1RB0RB_1LC0RG_---0LD_1RE0LE_1RF1LC_1LG1LA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_---0RD_1LE0RE_1LF1RC_1RG1RA_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
