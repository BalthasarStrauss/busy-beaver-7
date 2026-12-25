(* CTL7D_1040.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1040) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_00 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD1LD_1LE0LC_1RA0LD_1LA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD1RD_1RE0RC_1LA0RD_1RA1LG_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_01 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1RB_1LE0RD_1LF---_0LA0LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1LB_1RE0LD_1RF---_0RA0RD_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_02 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RE_0LA0LB_0RA1RC_1RE0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1LE_0RA0RB_0LA1LC_1LE0LG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_03 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_1LE0LC_1LF0LF_1RC0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD0LA_1RE0RC_1RF0RF_1LC0RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_04 : ~halts (TM_from_str "1RB0RG_0LC---_0LD1LC_1RE0LE_1RF1LA_1LG0LA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RD1RC_1LE0RE_1LF1RA_1RG0RA_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_05 : ~halts (TM_from_str "1RB0RG_0LC0LB_1LE0RD_1LC1RF_0RD1LA_0RA1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_1RE0LD_1RC1LF_0LD1RA_0LA1LC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_06 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RA1RD_1RE1LF_1LC1RD_1LC0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1LA1LD_1LE1RF_1RC1LD_1RC0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_07 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD1LC_1LA0LF_1RA1LA_1LC0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LE_1RD1RC_1RA0RF_1LA1RA_1RC0RE_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_08 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RF_1LE0LE_0RF0LD_0LA1LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LF_1RE0RE_0LF0RD_0RA1RG_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_09 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RA_1LE0LE_1RF0LD_0RC0RG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LA_1RE0RE_1LF0RD_0LC0LG_1LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_10 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RF_1LE0LE_1RF0LD_1LA0RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LF_1RE0RE_1LF0RD_1RA0LG_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_11 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_0LE0RG_0LA1LF_1LD1LB_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RD_0RE0LG_0RA1RF_1RD1RB_0RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_12 : ~halts (TM_from_str "1RB0RG_0RC---_1RD1LC_1LE1RA_0LF1LE_0RC0LE_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD1RC_1RE1LA_0RF1RE_0LC0RE_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_13 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_14 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RD0RB_1LE0RA_1LF0LF_1RC0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1LD0LB_1RE0LA_1RF0RF_1LC0RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1040_15 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LE1LD_1LA---_1LF0LF_0RA0LC_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RE1RD_1RA---_1RF0RF_0LA0RC_1RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_16 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0RB0LC_1RA1RB_1RE1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_0LB0RC_1LA1LB_1LE1LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_17 : ~halts (TM_from_str "1RB0RG_1LC1LB_---1LD_1LE1LF_1RF1LG_0LE0LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_---1RD_1RE1RF_1LF1RG_0RE0RF_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_18 : ~halts (TM_from_str "1RB0RG_1LC1LB_0LD0LC_1RD0RE_1LA1RF_0RA0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0RD0RC_1LD0LE_1RA1LF_0LA0RA_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_19 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LE1RD_0LB1LD_1RF1RB_---0RA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1RE1LD_0RB1RD_1LF1LB_---0LA_0LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_20 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1RF1RA_0LC0RD_0RB1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1LF1LA_0RC0LD_0LB1LC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_21 : ~halts (TM_from_str "1RB0RG_1LC1LF_---0LD_1RE0LE_0RF1LC_1LG1RE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_---0RD_1LE0RE_0LF1RC_1RG1LE_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_0LE0LD_0LF1RA_1RF1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_0RE0RD_0RF1LA_1LF1RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_23 : ~halts (TM_from_str "1RB0RG_1LC1RB_---1LD_1LE1LG_0LF0LE_1RF0RB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_---1RD_1RE1RG_0RF0RE_1LF0LB_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1040_24 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RD1RC_1LE0RA_1RB0LF_0RG0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LD1LC_1RE0LA_1LB0RF_0LG0RE_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
