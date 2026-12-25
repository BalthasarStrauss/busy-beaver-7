(* CTL7D_037.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 37) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF0LD_0LE---_1LF0LA_1RB1RE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RF0RD_0RE---_1RF0RA_1LB1LE_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF0LD_0LE---_1LF0LA_1RB1RE_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RF0RD_0RE---_1RF0RA_1LB1LE_0LF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_02 : ~halts (TM_from_str "1RB0LB_1LC1LA_0LD0RA_1RE0LA_0RF---_1RG0RC_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0RD0LA_1LE0RA_0LF---_1LG0LC_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_03 : ~halts (TM_from_str "1RB0LB_1LC1LA_0RE0RD_---0LE_1LB1RF_1RG1RC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0LE0LD_---0RE_1RB1LF_1LG1LC_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_04 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD1LA_1RF0RE_1RD0RA_1RB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_1LD1RA_1LF0LE_1LD0LA_1LB1LG_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_05 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RF0LD_1LA0LG_1LB0LE_1RB0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_1LF0RD_1RA0RG_1RB0RE_1LB0LC_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_06 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RF0LD_1LA1LG_1LB0LE_1RB0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_1LF0RD_1RA1RG_1RB0RE_1LB0LC_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_07 : ~halts (TM_from_str "1RB0LB_1LC1RC_0LA0RD_---1RE_1LA1RF_1RG1RE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0RA0LD_---1LE_1RA1LF_1LG1LE_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_08 : ~halts (TM_from_str "1RB0LB_1LC1RC_0LA1RD_---1LE_0RA0RF_1RE1RG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0RA1LD_---1RE_0LA0LF_1LE1LG_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_09 : ~halts (TM_from_str "1RB0LB_1LC1RD_0RB0RA_1LE1RF_---1LF_1LA1RG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_0LB0LA_1RE1LF_---1RF_1RA1LG_1LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_10 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RE0LD_1RA0LC_1RF0RF_1RG---_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1LE0RD_1LA0RC_1LF0LF_1LG---_1RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_11 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LA0LD_1LA0LF_0RF---_0RG0RC_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RA0RD_1RA0RF_0LF---_0LG0LC_1RE1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_12 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RE0LD_0LC1LF_0RA1RA_1LC1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LE0RD_0RC1RF_0LA1LA_1RC1RG_---1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_13 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RF0LD_1LA0LD_0RC---_1RG0RG_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LF0RD_1RA0RD_0LC---_1LG0LG_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_037_14 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_0LE0LF_0RF0RD_1LA1RF_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_---0RD_0RE0RF_0LF0LD_1RA1LF_0LF1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_037_15 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE0LF_1LF1RB_1LA1RF_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_---0RD_1RE0RF_1RF1LB_1RA1LF_0LF0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_16 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LA0RD_1RF1RE_1LA1RD_0RA0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_0RA0LD_1LF1LE_1RA1LD_0LA0LD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_17 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0LE_1RG0LC_0LF0RA_0LC1LE_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1RD0RE_1LG0RC_0RF0LA_0RC1RE_1LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_18 : ~halts (TM_from_str "1RB0LB_1RC0LA_0LD0RC_0RF1RE_1LB---_1RG1RC_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0RD0LC_0LF1LE_1RB---_1LG1LC_1LB0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_19 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RA_1LA0RE_1RF0RE_1LB0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LA_1RA0LE_1LF0LE_1RB0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_20 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD1RB_0RE0RB_0LF1LG_1LA---_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD1LB_0LE0LB_0RF1RG_1RA---_0RG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_21 : ~halts (TM_from_str "1RB0LB_1RC0LC_1RD1RG_1LE0RA_1LF1LE_0RD0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1LD1LG_1RE0LA_1RF1RE_0LD0RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_22 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD---_1RE0LE_1RA0RF_1LG1RF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD---_1LE0RE_1LA0LF_1RG1LF_1RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_23 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD---_1RF0LE_1RA0RF_1LC0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD---_1LF0RE_1LA0LF_1RC0LG_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_037_24 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0RB_0RA0LE_0LE1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD0LB_0LA0RE_0RE1RF_0RA0RG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
