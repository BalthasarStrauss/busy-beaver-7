(* CTL7D_845.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 845) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_00 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD1LE_1LE0RB_1LF1LD_0LA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD1RE_1RE0LB_1RF1RD_0RA0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_0LA0LG_1LA1LC_1RE0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_0RA0RG_1RA1RC_1LE0RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RA_1LA1LG_0LC0LE_1LA1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0LA_1RA1RG_0RC0RE_1RA1LF_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RB_1LA0RG_1RF0LA_1LE0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LB_1RA0LG_1LF0RA_1RE0RF_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD---_1LA0LA_1RF0RF_1LE0LD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD---_1RA0RA_1LF0LF_1RE0RD_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD---_1LE0LB_1LF1RE_1LA0LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD---_1RE0RB_1RF1LE_1RA0RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_06 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RG_1LA0RE_1RF0LA_1RB0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LG_1RA0LE_1LF0RA_1LB0RA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_07 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0RA_1LB1LG_1LF1LE_1RC0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD0LA_1RB1RG_1RF1RE_1LC0RA_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_08 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LB1RD_1RE0RA_1RF1RG_1RC0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RB1LD_1LE0LA_1LF1LG_1LC0RA_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_09 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RB_0RE0RB_1LF1LA_0LA0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD1LB_0LE0LB_1RF1RA_0RA0LA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_10 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD---_1LE0RB_0LF1LD_0LA1RG_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD---_1RE0LB_0RF1RD_0RA1LG_1RG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_11 : ~halts (TM_from_str "1RB0LE_1LC---_0LE1RD_1RG0RE_1LF1LG_1RC0LF_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0RE1LD_1LG0LE_1RF1RG_1LC0RF_0LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_12 : ~halts (TM_from_str "1RB0LE_1LC0LA_0RA0LD_1LB0RA_1LF---_1RG1LC_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RA_0LA0RD_1RB0LA_1RF---_1LG1RC_0LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_13 : ~halts (TM_from_str "1RB0LE_1LC0LE_0LD0LC_0LE0RG_1RE1RF_1LD---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RE_0RD0RC_0RE0LG_1LE1LF_1RD---_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_14 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LD1LC_1RE0LF_0RA1RE_0LC1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RE_1RD1RC_1LE0RF_0LA1LE_0RC1RG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_15 : ~halts (TM_from_str "1RB0LE_1LC0LF_1LD1LB_0RA1LA_1RD0RB_---0LG_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1RD1RB_0LA1RA_1LD0LB_---0RG_1LG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_16 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RG1LD_1RE---_1LA0RF_0LG1RE_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LG1RD_1LE---_1RA0LF_0RG1LE_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_17 : ~halts (TM_from_str "1RB0LE_1LC0RG_---1RD_1RE0LC_1LF0LB_1LA1LF_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_---1LD_1LE0RC_1RF0RB_1RA1RF_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_18 : ~halts (TM_from_str "1RB0LE_1LC0RG_---1RD_1RE1RE_1LF0LB_1LA1LF_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_---1LD_1LE1LE_1RF0RB_1RA1RF_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_19 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1LB_0RA0LE_0LF---_1RG0LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD1RB_0LA0RE_0RF---_1LG0RC_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_845_20 : ~halts (TM_from_str "1RB0LE_1LC1LD_0RF0LD_1LE1LB_1RC1LA_1RG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_0LF0RD_1RE1RB_1LC1RA_1LG1LE_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_21 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD0LC_1LA0LA_1RG0RF_0RG---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RD0RC_1RA0RA_1LG0LF_0LG---_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_22 : ~halts (TM_from_str "1RB0LE_1LC1RB_0LE1LD_0LC0LA_0LF0RB_0RG1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_0RE1RD_0RC0RA_0RF0LB_0LG1LF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_23 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RF1LD_0LE0LD_0LB1LE_---0RB_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LF1RD_0RE0RD_0RB1RE_---0LB_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_845_24 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RD_0RE0RA_1LF1LB_1LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LD_0LE0LA_1RF1RB_1RB0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
