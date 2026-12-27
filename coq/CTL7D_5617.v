(* CTL7D_5617.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5617) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_00 : ~halts (TM_from_str "1RB1LB_1LC1RG_0RF1LD_1LE0LC_0LC0LB_1RA---_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_0LF1RD_1RE0RC_0RC0RB_1LA---_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_01 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LC0RB_0RE0RC_0RF1RF_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LD_1RC0LB_0LE0LC_0LF1LF_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_02 : ~halts (TM_from_str "1RB1LB_1RC0RE_1LD---_0LD1RA_1RC0RF_0RC0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LE_1RD---_0RD1LA_1LC0LF_0LC0LG_1RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5617_03 : ~halts (TM_from_str "1RB1LC_0LC1LG_0LB1RD_1RE0RD_0RF0LG_1LB0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RG_0RB1LD_1LE0LD_0LF0RG_1RB0LF_---1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_04 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RF_0LE---_1LB0LE_0RB1LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0LF_0RE---_1RB0RE_0LB1RG_0RF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LA_1RA0RE_1RF0LD_---0RG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RA_1LA0LE_1LF0RD_---0LG_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD1LF_1LE1RD_0LA1RB_0LG0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD1RF_1RE1LD_0RA1LB_0RG0RA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_07 : ~halts (TM_from_str "1RB1LC_1LC1RB_0RB1LD_0LE0LG_0RF---_1RC0RC_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0LB1RD_0RE0RG_0LF---_1LC0LC_0RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_08 : ~halts (TM_from_str "1RB1LC_1LC1RB_0RB1LD_1LE0LG_0LF---_1RC0RC_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0LB1RD_1RE0RG_0RF---_1LC0LC_0RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_09 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LC0LD_1LE1LD_0RF1RB_---0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1RC0RD_1RE1RD_0LF1LB_---0LG_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_10 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LD0LD_0LE1LD_0RF1RA_0RG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1RD0RD_0RE1RD_0LF1LA_0LG1LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_11 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RE_1LE0LA_1LF1RE_0LG1LD_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LE_1RE0RA_1RF1LE_0RG1RD_0LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_12 : ~halts (TM_from_str "1RB1LD_0RC1RA_1LD---_1LE0LG_0LA0LF_0RA1RE_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1RD---_1RE0RG_0RA0RF_0LA1LE_0RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_13 : ~halts (TM_from_str "1RB1LD_1LC0LG_0RD1LC_---1RE_0RC1RF_1RA1LB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_0LD1RC_---1LE_0LC1LF_1LA1RB_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_14 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RA1LA_0LE0LC_1RF0LG_0RG---_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0LA1RA_0RE0RC_1LF0RG_0LG---_0LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_15 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RE1LA_1LB0LC_1LF0RF_1RB0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0LE1RA_1RB0RC_1RF0LF_1LB0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_16 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_0RG0LC_1LF0RB_1LG---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_0LG0RC_1RF0LB_1RG---_1LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LF0LE_1LC0LG_---0LE_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RF0RE_1RC0RG_---0RE_0RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_18 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD1RF_1LE1LD_0LA0LB_---0RE_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_0LD1LF_1RE1RD_0RA0RB_---0LE_0LF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_19 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LE_0RC0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RE_0LC0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_20 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_0RG0LE_1LF1LE_0RC0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_0LG0RE_1RF1RE_0LC0RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_21 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_1LG0LE_0LF1LE_0RD0RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_1RG0RE_0RF1RE_0LD0LC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_22 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LE1RE_0RG0LF_1RG0LB_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RE1LE_0LG0RF_1LG0RB_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5617_23 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RE_1LA0LF_0RF0LD_0LA0RG_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LE_1RA0RF_0LF0RD_0RA0LG_1LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5617_24 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RA_0LA0LC_1RF0LG_1LE1RE_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LA_0RA0RC_1LF0RG_1RE1LE_1LC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
