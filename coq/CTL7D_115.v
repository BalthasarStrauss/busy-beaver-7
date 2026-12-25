(* CTL7D_115.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 115) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_00 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LD0LB_0RE0LC_1RF0LE_0RD0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1RD0RB_0LE0RC_1LF0RE_0LD0LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_01 : ~halts (TM_from_str "1RB0RG_1LC0LG_0RE0LD_1LC1LD_1LF1RE_---1LA_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_0LE0RD_1RC1RD_1RF1LE_---1RA_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LC_1RE1LC_0LF---_1LA0RF_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0RC_1LE1RC_0RF---_1RA0LF_0RE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF0LD_0LE0LD_0RF1LD_1LA---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RF0RD_0RE0RD_0LF1RD_1RA---_0RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF1RD_0RF1LE_0LD0LE_1LA---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RF1LD_0LF1RE_0RD0RE_1RA---_0RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF1RD_0RG0LE_1LD0RB_0LD---_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RF1LD_0LG0RE_1RD0LB_0RD---_1RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1LD_0LB---_1LF1RF_1LG1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE1RD_0RB---_1RF1LF_1RG1RF_1LB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_07 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC0LE_0LF0RA_0LB1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LE0RD_1RC0RE_0RF0LA_0RB1LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_08 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1RA0LF_1RA1LG_---0LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LE0RD_1LA0RF_1LA1RG_---0RG_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_09 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF1LD_0LE1LC_1LA1LB_---0RA_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LF1RD_0RE1RC_1RA1RB_---0LA_0RB1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_---1LA_1RD1RE_1LF0LC_0LA0LF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_---1RA_1LD1LE_1RF0RC_0RA0RF_0RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD1LA_0LF1RE_0RB0LE_0RA1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1RD1RA_0RF1LE_0LB0RE_0LA1RF_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LC_1LA0LF_0RF---_1RA0LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD0RC_1RA0RF_0LF---_1LA0RF_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LC_1LA0LF_0RF---_1RA1RC_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD0RC_1RA0RF_0LF---_1LA1LC_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0RD_1RA0RB_1RC1LF_0LD0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RE0LD_1LA0LB_1LC1RF_0RD0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_15 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE1LD_0LE---_0RA1LF_0LC0RG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE1RD_0RE---_0LA1RF_0RC0LG_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_16 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE1LD_0LE---_0RA1LF_0LC0RG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE1RD_0RE---_0LA1RF_0RC0LG_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_17 : ~halts (TM_from_str "1RB0RG_1LC0RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_115_18 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RD0LC_1LE1RF_0RF0LE_1RA---_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_1LD0RC_1RE1LF_0LF0RE_1LA---_1LC1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_19 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1LA1RC_0LC1RF_0RB0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1RA1LC_0RC1LF_0LB0LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_20 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1RA1RC_1LF0LB_0RC0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1LA1LC_1RF0RB_0LC0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_21 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1RA1RC_1LF0LB_0RE0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1LA1LC_1RF0RB_0LE0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_22 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1RA1RC_1LF0LE_0RC1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1LA1LC_1RF0RE_0LC1LB_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_23 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1RA1RC_1LF0LE_0RC1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1LA1LC_1RF0RE_0LC1LB_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_115_24 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1RA1RC_1LF0RC_1RB0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1LA1LC_1RF0LC_1LB0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
