(* CTL7D_3721.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3721) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_00 : ~halts (TM_from_str "1RB1RC_1LC0RD_---1RD_1RB1LE_0RC1LF_1RA0LG_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_---1LD_1LB1RE_0LC1RF_1LA0RG_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_02 : ~halts (TM_from_str "1RB1RC_1LC1RA_0RF1LD_1LE0LE_0RA0LD_1RG1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_0LF1RD_1RE0RE_0LA0RD_1LG1LC_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_03 : ~halts (TM_from_str "1RB1RC_1LC1RE_---1LD_1LA0LD_1RF1RF_1RG1RF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_---1RD_1RA0RD_1LF1LF_1LG1LF_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_04 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RF_1RA0LE_0RC0LD_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LF_1LA0RE_0LC0RD_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_05 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD1RB_0LF1LE_0RG0LD_1RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1RD1LB_0RF1RE_0LG0RD_1LA0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_06 : ~halts (TM_from_str "1RB1RC_1RC0RC_1RD0RB_1LE1LF_0LG0LD_1RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1LD0LB_1RE1RF_0RG0RD_1LA0RF_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3721_07 : ~halts (TM_from_str "1RB1RC_1RC1RA_0LD0RF_1LD0LE_0LA1LA_0RD0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LA_0RD0LF_1RD0RE_0RA1RA_0LD0LG_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_08 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RG_0RF0LE_1LB0LD_0LG---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LG_0LF0RE_1RB0RD_0RG---_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_09 : ~halts (TM_from_str "1RB1RD_0LC0LF_1RC0RD_1RE1RG_1LF1LB_0LA0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RF_1LC0LD_1LE1LG_1RF1RB_0RA0RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_10 : ~halts (TM_from_str "1RB1RD_0LC0RA_---1LD_1RA1LE_0LG0LF_1LD0LD_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_---1RD_1LA1RE_0RG0RF_1RD0RD_0RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_11 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RD1LC_1RG1LE_---0LF_0RB0LD_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1LD1RC_1LG1RE_---0RF_0LB0RD_1RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_12 : ~halts (TM_from_str "1RB1RD_0RC0LE_1RD---_1RE0LG_0LF1RA_1LA1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_1LD---_1LE0RG_0RF1LA_1RA1RF_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_13 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD1LE_0LE0LC_1RA1LD_0RG0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD1RE_0RE0RC_1LA1RD_0LG0LD_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_14 : ~halts (TM_from_str "1RB1RD_1LC---_1RA0LD_1LE1RC_1RF0LG_1LE0RD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LA0RD_1RE1LC_1LF0RG_1RE0LD_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_15 : ~halts (TM_from_str "1RB1RD_1LC0LB_1LD1LC_0RE---_1RF1LE_1LB1RG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1RD1RC_0LE---_1LF1RE_1RB1LG_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_16 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA0LB_0LE0LD_1RE0RF_1LG1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LA0RB_0RE0RD_1LE0LF_1RG1LC_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_17 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LB_0RE1RA_1RF0RB_1RG1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RB_0LE1LA_1LF0LB_1LG1RC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_18 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LD1LB_1RE1RF_1LA---_1RA0RA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0RD1RB_1LE1LF_1RA---_1LA0LA_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_19 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LD1LB_1RE1RF_1RF---_1RG0RA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0RD1RB_1LE1LF_1LF---_1LG0LA_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_20 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LF1LD_0RE0RA_0RA0LC_0RA0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RF1RD_0LE0LA_0LA0RC_0LA0RB_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_21 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0LB_1RE1RD_0RA1RF_0RC---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA0RB_1LE1LD_0LA1LF_0LC---_1LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_22 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RB1LD_1LC0RE_1RA0LF_0LG---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LB1RD_1RC0LE_1LA0RF_0RG---_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3721_23 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RB1LD_1LC0RE_1RC0LF_0LG---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LB1RD_1RC0LE_1LC0RF_0RG---_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3721_24 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LC0LD_1RE0LF_1RA1RD_1RC1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RC0RD_1LE0RF_1LA1LD_1LC1RD_0LC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
