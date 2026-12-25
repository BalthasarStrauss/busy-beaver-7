(* CTL7D_454.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 454) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_454_00 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RD_1RE0RF_1LA0RG_1LA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LD_1LE0LF_1RA0LG_1RA0RF_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_454_01 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RD_1RE0RF_1LA1RG_1LA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LD_1LE0LF_1RA1LG_1RA0RF_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_02 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RD_1RE1RG_0LA0RA_1LA1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LD_1LE1LG_0RA0LA_1RA1RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_03 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RG_1LE0RE_0LF0LF_1RA0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LG_1RE0LE_0RF0RF_1LA0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_04 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LC1LD_0RE1RF_0RG0LF_1RA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RC1RD_0LE1LF_0LG0RF_1LA0RE_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_05 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0RA_0LE1LE_0LA1LE_1LE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD0LA_0RE1RE_0RA1RE_1RE0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD1RD_0RE0RG_1LF---_1LA0LA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD1LD_0LE0LG_1RF---_1RA0RA_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_07 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RD_1LE0RF_0RC1RA_1LA0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1LD_1RE0LF_0LC1LA_1RA0RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_08 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LG_1RE---_1LA1RE_1LE1LF_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RG_1LE---_1RA1LE_1RE1RF_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_09 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD1RC_1LE1LD_1LB0RC_1LD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD1LC_1RE1RD_1RB0LC_1RD0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_10 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD0LA_1LE0RB_1RB0LD_1RE1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD0RA_1RE0LB_1LB0RD_1LE1RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_11 : ~halts (TM_from_str "1RB0LF_0RC1LG_0LD0RC_1RE1LA_1RC0LD_1LE0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0RD0LC_1LE1RA_1LC0RD_1RE0RB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_12 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_1LE---_1LG1RA_0RD1LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_1RE---_1RG1LA_0LD1RC_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_13 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_1LE---_1RG1RA_0RD1LC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_1RE---_1LG1LA_0LD1RC_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_14 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD0RB_0LE1LF_1LA0RD_1LG1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0RD0LB_0RE1RF_1RA0LD_1RG1RD_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_15 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LC0RD_0LE0RA_1LA0LB_1LG0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RC0LD_0RE0LA_1RA0RB_1RG0LG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_16 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0LC_1LE0LC_1RB0LA_1RG1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0RC_1RE0RC_1LB0RA_1LG1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_17 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LD0RG_0LE0RG_---1RF_1LA0LA_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1RD0LG_0RE0LG_---1LF_1RA0RA_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_18 : ~halts (TM_from_str "1RB0LF_0RC1RD_0RD1LG_1LE1RA_1LF0LC_1RA0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_0LD1RG_1RE1LA_1RF0RC_1LA0RA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_19 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0RF_1LE---_1RA1LA_1LA1LG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD0LF_1RE---_1LA1RA_1RA1RG_0LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_20 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LE_1LC0LB_1RA---_1RD0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1RE_1RC0RB_1LA---_1LD0RG_1RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_21 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LC1RD_0RE1RG_1LF---_1LA0LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RC1LD_0LE1LG_1RF---_1RA0RA_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_22 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD1RB_1RE0RD_1RF0LC_1LA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD1LB_1LE0LD_1LF0RC_1RA0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_23 : ~halts (TM_from_str "1RB0LF_1LC---_0LD1LB_0RE1LF_1RD1RD_0LC0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0RD1RB_0LE1RF_1LD1LD_0RC0LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_454_24 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RD0LB_---1RE_0RA0RG_1RG1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LD0RB_---1LE_0LA0LG_1LG1RA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
