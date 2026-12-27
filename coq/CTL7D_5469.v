(* CTL7D_5469.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5469) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_00 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE0LD_1RC1LF_---0LF_1LG0LD_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RE0RD_1LC1RF_---0RF_1RG0RD_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_01 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RA_0LE0LD_0RB0LF_1RA0LG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1RD1LA_0RE0RD_0LB0RF_1LA0RG_1LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_02 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LG0LD_1LE0RD_1RF0LF_0LB0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RD_1RG0RD_1RE0LD_1LF0RF_0RB0LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5469_03 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LD1RC_1RA0LE_1LF0LE_1LC1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LB_1RD1LC_1LA0RE_1RF0RE_1RC1RG_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LG0LD_1LE1LF_1LA0RA_---0LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RG0RD_1RE1RF_1RA0LA_---0RG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_05 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_0LE0LC_1LA0LF_0LG1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RB_0RE0RC_1RA0RF_0RG1LE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_06 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1RF_1LB0LE_0RB0LD_1RC1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD1LF_1RB0RE_0LB0RD_1LC1RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_07 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LE_1RA1LE_1RA0LF_0RA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD0RE_1LA1RE_1LA0RF_0LA0RC_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_08 : ~halts (TM_from_str "1RB0RB_0LC0LA_1LE1RD_1RC1RG_0RD0LF_0LF0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RA_1RE1LD_1LC1LG_0LD0RF_0RF0RB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5469_09 : ~halts (TM_from_str "1RB0RB_0LC1RG_1RD1LD_1RA0LE_---0LF_0LD0LG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LG_1LD1RD_1LA0RE_---0RF_0RD0RG_0LC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_10 : ~halts (TM_from_str "1RB0RB_0RC0LD_0LC1RD_1LE1RC_---1LF_0LA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_0RC1LD_1RE1LC_---1RF_0RA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_11 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LC1RD_1LE1RD_---1LF_0LA0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1RC1LD_1RE1LD_---1RF_0RA0RG_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_12 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD---_0LD0RA_0RF0RA_1LG1RD_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD---_0RD0LA_0LF0LA_1RG1LD_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_13 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1LE_0LA---_0RF0LG_1LC1RF_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_1RD1RE_0RA---_0LF0RG_1RC1LF_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_14 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RC_0LA1LF_---0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD0RE_1RB1LC_0RA1RF_---0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_15 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_1LA1LE_0LA0LF_1LG1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RD1LC_1RA1RE_0RA0RF_1RG1RB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_16 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LD0LB_0LG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_1RD0RB_0RG1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_17 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1RC0LB_1LG1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_1LC0RB_1RG1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_18 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_0LE1RC_0LA1LC_1LG1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_0RE1LC_0RA1RC_1RG1RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_19 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LB_1LE1LD_0RA0LF_1LD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD0RB_1RE1RD_0LA0RF_1RD0RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_20 : ~halts (TM_from_str "1RB0RB_0RC1RG_0LD1RA_1LE---_0LF1LF_0RA0LG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_0RD1LA_1RE---_0RF1RF_0LA0RG_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_21 : ~halts (TM_from_str "1RB0RB_1LC0RC_0LA0LD_0LE---_0LF1LA_0RG1LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_0RA0RD_0RE---_0RF1RA_0LG1RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_22 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LE1RD_0LE1RC_0RC1LF_---0LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1RE1LD_0RE1LC_0LC1RF_---0RG_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_23 : ~halts (TM_from_str "1RB0RB_1RC0RB_1LD1RD_1LF0LE_1RC0LC_1LG1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LB_1RD1LD_1RF0RE_1LC0RC_1RG1RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5469_24 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0LF_1LF0RE_0RA0RC_0LE1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD0RF_1RF0LE_0LA0LC_0RE1RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
