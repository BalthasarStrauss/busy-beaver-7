(* CTL7D_4186.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4186) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_00 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0RG1RE_0RA1RF_0LA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0LG1LE_0LA1LF_0RA1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4186_01 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LC_0RA1RG_1LF0RC_1LG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RC_0LA1LG_1RF0LC_1RG1RF_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_02 : ~halts (TM_from_str "1RB1RE_1LC1LC_0LD1LB_1RE1LC_0RA0RF_1RG0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_0RD1RB_1LE1RC_0LA0LF_1LG0LB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_03 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RE0LD_0LB0RB_1RF0RC_0RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1LE0RD_0RB0LB_1LF0LC_0LA0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4186_04 : ~halts (TM_from_str "1RB1RE_1LC1LE_1RA0LD_1LB0LA_1LG0LF_---0RC_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_1LA0RD_1RB0RA_1RG0RF_---0LC_1LC1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_05 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD0LB_1RE0LG_1LB0RF_1LB0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD0RB_1LE0RG_1RB0LF_1RB0LA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_06 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD0RF_0LC0LA_0LB1RF_0RG---_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD0LF_0RC0RA_0RB1LF_0LG---_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4186_07 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD0RE_1LE---_1RF1LB_1RA0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_0LD0LE_1RE---_1LF1RB_1LA0RG_0RA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_08 : ~halts (TM_from_str "1RB1RE_1RC1LC_0LD1LB_1RE1LC_0RA0RF_1RG0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RC_0RD1RB_1LE1RC_0LA0LF_1LG0LB_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_09 : ~halts (TM_from_str "1RB1RF_0LC0RA_0LD1LC_0RA0RE_0RE0LF_1RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_0RD1RC_0LA0LE_0LE0RF_1LG0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4186_10 : ~halts (TM_from_str "1RB1RF_0LC0RB_1LE1LD_0LC1LC_1LA0LC_1RG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LB_1RE1RD_0RC1RC_1RA0RC_1LG0LA_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_11 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RE_1RC0LG_1LF0LA_1LG0LB_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LE_1LC0RG_1RF0RA_1RG0RB_1RD1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_12 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LC0RB_0LE0RG_1RA1LE_0RD1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RC0LB_0RE0LG_1LA1RE_0LD1RB_0LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_13 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD0LD_1LE0RC_0RF1LC_---1RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1RD0RD_1RE0LC_0LF1RC_---1LG_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_14 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0LG_1LE1RD_1LE0LF_1LA0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_0RD0RG_1RE1LD_1RE0RF_1RA0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_15 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1RB_1RE---_0LF1LF_1LA1LE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD1LB_1LE---_0RF1RF_1RA1RE_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_16 : ~halts (TM_from_str "1RB1RF_0RC1LA_1RD0LD_0RE1LG_1LA0LB_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_1LD0RD_0LE1RG_1RA0RB_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_17 : ~halts (TM_from_str "1RB1RF_0RC1LC_1RD1RE_1LB0LD_0LA1RG_0RA---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RC_1LD1LE_1RB0RD_0RA1LG_0LA---_0LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_18 : ~halts (TM_from_str "1RB1RF_1LC---_1LF0LD_1RE0LC_0LA0RG_1LD1LF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RF0RD_1LE0RC_0RA0LG_1RD1RF_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_19 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RA1LD_0RE1LE_0LG1RA_1LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LA1RD_0LE1RE_0RG1LA_1RG0LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_20 : ~halts (TM_from_str "1RB1RF_1LC0LC_---1LD_1LE0LF_1RA1LG_1RB0LG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_---1RD_1RE0RF_1LA1RG_1LB0RG_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_21 : ~halts (TM_from_str "1RB1RF_1LC0LE_0LD0LC_1RD1LB_0LG1RF_0RG---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0RD0RC_1LD1RB_0RG1LF_0LG---_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_22 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RE0LD_1LC0LG_1RF0RE_1LB0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1LE0RD_1RC0RG_1LF0LE_1RB0LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4186_23 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RD0LD_1RA0LE_0RA0LA_0LE1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_0LD0RD_1LA0RE_0LA0RA_0RE1LG_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4186_24 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE1LD_1LB0LC_0RA1LG_0LF1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RE1RD_1RB0RC_0LA1RG_0RF1LB_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
