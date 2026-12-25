(* CTL7D_970.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 970) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_00 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RD0LB_---1RA_1LB1RF_0RE0RG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_0LD0RB_---1LA_1RB1LF_0LE0LG_1LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_01 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LA0LD_1RE0LE_0RB0LG_0LD1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RA0RD_1LE0RE_0LB0RG_0RD1RD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_02 : ~halts (TM_from_str "1RB0RB_1LC1RC_1LD0RA_1LE1LB_1RD0LF_0LD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_1RD0LA_1RE1RB_1LD0RF_0RD0RG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_03 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_0RB0LE_1LF0RE_0LG---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_0LB0RE_1RF0LE_0RG---_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_970_04 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LC0LD_1RE0LF_0RA0RG_0LA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RC0RD_1LE0RF_0LA0LG_0RA1LG_1RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_05 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1RD_1LE0LC_---0LF_1RG0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1LD_1RE0RC_---0RF_1LG0RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_06 : ~halts (TM_from_str "1RB0RB_1RC0LB_1RD---_1LE1RA_1LF0LE_0LG0LF_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1LD---_1RE1LA_1RF0RE_0RG0RF_1LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_07 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD0RA_0RE1LC_1LF0LG_1RA0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD0LA_0LE1RC_1RF0RG_1LA0RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_08 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD0RD_1RE0LB_---1RF_0LA0RG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD0LD_1LE0RB_---1LF_0RA0LG_0RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_0RD1LF_0LE1RB_1LC0LF_0LG1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_0LD1RF_0RE1LB_1RC0RF_0RG1RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_10 : ~halts (TM_from_str "1RB0RC_0LA---_1LD1RG_0LE0LD_0LF0LG_1RF1LA_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1RD1LG_0RE0RD_0RF0RG_1LF1RA_1LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_11 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD0RG_1LE0LC_1LA1RB_1LC1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD0LG_1RE0RC_1RA1LB_1RC1LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_12 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD1RF_0LA0LE_1RF0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1RD1LF_0RA0RE_1LF0RF_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_13 : ~halts (TM_from_str "1RB0RC_0LC0RE_1LD1LB_1LA0RG_1RC1RF_0RE0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_1RD1RB_1RA0LG_1LC1LF_0LE0RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_14 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RB1LD_1LC0LC_0RG1RF_0RB1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1LB1RD_1RC0RC_0LG1LF_0LB1LA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_15 : ~halts (TM_from_str "1RB0RC_0RC---_1LD1RG_1LE0RE_0LF1LD_1LG0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD1LG_1RE0LE_0RF1RD_1RG0RE_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_16 : ~halts (TM_from_str "1RB0RC_0RC0RA_1LD0LE_1RC0LF_1LC1LA_1LG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_1RD0RE_1LC0RF_1RC1RA_1RG0RA_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_17 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD0LD_0RE0LG_1LF1RD_1LA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD0RD_0LE0RG_1RF1LD_1RA0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_18 : ~halts (TM_from_str "1RB0RC_1LA1RG_0RB1RD_1LE0LF_0LF0LD_1RA0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LG_0LB1LD_1RE0RF_0RF0RD_1LA0RD_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_970_19 : ~halts (TM_from_str "1RB0RC_1LC---_1RG1LD_1RE1LF_1RG0LD_1LE1LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LG1RD_1LE1RF_1LG0RD_1RE1RD_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_20 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RC_0LF1RC_1LB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LC_0RF1LC_1RB0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_970_21 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_1LA1LC_1LG0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_1RA1RC_1RG0LB_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_22 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LF_0LD1RG_1LG0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RF_0RD1LG_1RG0RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_23 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE1LD_0LC0LG_0RA1LF_0LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LE1RD_0RC0RG_0LA1RF_0RA1RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_970_24 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LD0RD_0LE1LD_1RF0LF_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RD0LD_0RE1RD_1LF0RF_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
