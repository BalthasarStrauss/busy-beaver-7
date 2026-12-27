(* CTL7D_3347.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3347) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_00 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE0RB_1RA0LB_0RE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE0LB_1LA0RB_0LE1LG_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_01 : ~halts (TM_from_str "1RB0LB_1RC---_0RD1LF_1RE0LF_0RF0RA_1LG0RA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_0LD1RF_1LE0RF_0LF0LA_1RG0LA_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_02 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA0RE_1RA1LF_0LD1RC_0LG1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RA0LE_1LA1RF_0RD1LC_0RG1RB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_03 : ~halts (TM_from_str "1RB0LB_1RC0RA_0LD---_1LF1RE_0RD0RA_1LG0LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_0RD---_1RF1LE_0LD0LA_1RG0RG_1LE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3347_04 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RE_1RB0LA_0RC---_0LC1RG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LE_1LB0RA_0LC---_0RC1LG_0LD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_05 : ~halts (TM_from_str "1RB0LB_1RC1LD_0LD0RG_0LE1LB_0LF1RF_1LA---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_0RD0LG_0RE1RB_0RF1LF_1RA---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_06 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0RF_1LA1LD_0LG1LF_0RB0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0LF_1RA1RD_0RG1RF_0LB0RA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_07 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RA0LE_1LB0LD_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LA0RE_1RB0RD_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_08 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_0LF1LC_1RF0RB_0RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_0RF1RC_1LF0LB_0LA0LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_09 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0LD_1LB0RF_0RD0LC_1RG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_1RA0RD_1RB0LF_0LD0RC_1LG---_0LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_10 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LD0RB_1LA1LD_---1RF_0RG0RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_1RD0LB_1RA1RD_---1LF_0LG0LA_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_11 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1LC_1LG0RE_1LF0RC_1LE---_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_1RA1RC_1RG0LE_1RF0LC_1RE---_0RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_12 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0LD_1RE0LE_1RA1RF_1LC1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0RD_1LE0RE_1LA1LF_1RC1LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_13 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LE_1LA1LG_1RF1LA_1LC1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RE_1RA1RG_1LF1RA_1RC1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_14 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RF_0RE1RA_0LD1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LF_0LE1LA_0RD1RG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_15 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0LE_0LA---_1RA1LC_0RE0RG_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0RE_0RA---_1LA1RC_0LE0LG_0LF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_16 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_1LG1LA_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_1RG1RA_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3347_17 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1RE0LG_0RA1LG_0RD0RB_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_1LE0RG_0LA1RG_0LD0LB_0RE0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_18 : ~halts (TM_from_str "1RB0LC_1LA1LA_1RD0LA_0RE1RG_1RF1RD_1LB---_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RA_1LD0RA_0LE1LG_1LF1LD_1RB---_0RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_19 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD0LD_0RE1LG_1LA1RD_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD0RD_0LE1RG_1RA1LD_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3347_20 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB0LA_1RF0LE_1LA0RC_0LF1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB0RA_1LF0RE_1RA0LC_0RF1LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_21 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RG_---1RF_1RA1RB_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LG_---1LF_1LA1LB_0RB1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_22 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LG_---1RE_0LF0RF_0RA0RC_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB1RG_---1LE_0RF0LF_0LA0LC_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_23 : ~halts (TM_from_str "1RB0LC_1LB0RC_1RE0LD_1LC0LF_1RB1LA_1LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LC_1LE0RD_1RC0RF_1LB1RA_1RA0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3347_24 : ~halts (TM_from_str "1RB0LC_1LC0LF_1RD0LB_1RE0RC_0RA1RG_1RE1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_1LD0RB_1LE0LC_0LA1LG_1LE1RB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
