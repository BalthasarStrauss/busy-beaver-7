(* CTL7D_5180.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5180) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_00 : ~halts (TM_from_str "1RB0LA_1RC1RA_1LD0RE_0LF1LA_1RG0RC_1LF1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1RD0LE_0RF1RA_1LG0LC_1RF1RB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_01 : ~halts (TM_from_str "1RB0LB_0LC---_0RF0RD_1RE0LF_1RF0RF_1LG0RG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_0LF0LD_1LE0RF_1LF0LF_1RG0LG_1RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_02 : ~halts (TM_from_str "1RB0LB_0LC---_1LF1RD_0RE0RA_1RC1RG_1LE0LG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_1RF1LD_0LE0LA_1LC1LG_1RE0RG_1RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_03 : ~halts (TM_from_str "1RB0LB_0LC0RF_---1LD_0LE1LC_1LF1RB_1RG1LA_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_---1RD_0RE1RC_1RF1LB_1LG1RA_1LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_04 : ~halts (TM_from_str "1RB0LB_0RC0RC_1LD1LE_0LA0LE_1RF0LC_0RD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LC_1RD1RE_0RA0RE_1LF0RC_0LD1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_05 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1LC_1RE1RE_0LF0RG_1RC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1LD1RC_1LE1LE_0RF0LG_1LC1RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_06 : ~halts (TM_from_str "1RB0LB_1LC0LB_1LD0RB_0RE0LB_1RC1RF_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_1RD0LB_0LE0RB_1LC1LF_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_07 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LA0LC_1RF1RE_0RD---_1RG0LF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_1RA0RC_1LF1LE_0LD---_1LG0RF_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5180_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RA0LD_1LE1LF_1RF1LG_0RC0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LA0RD_1RE1RF_1LF1RG_0LC0LE_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_09 : ~halts (TM_from_str "1RB0LB_1LC1RC_1LD0RA_0RE0LA_1RC1RF_1LB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_1RD0LA_0LE0RA_1LC1LF_1RB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_10 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD1LC_0LE0LG_0RA1RE_---0RE_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD1RC_0RE0RG_0LA1LE_---0LE_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_11 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0LA_1LA1RE_1RF0LF_1LE0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0RA_1RA1LE_1LF0RF_1RE0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_12 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RF_1LA0LD_0LG1LB_1RB1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD0LF_1RA0RD_0RG1RB_1LB1LA_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_13 : ~halts (TM_from_str "1RB0LB_1RC1LC_0LD0LB_1RE0LD_1RF0RD_1LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RC_0RD0RB_1LE0RD_1LF0LD_1RA0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_14 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RC_0LE1RB_---1LD_1RG0LA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LC_0RE1LB_---1RD_1LG0RA_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_15 : ~halts (TM_from_str "1RB0LB_1RC1RD_0RD1LG_1LE0RA_1LF0LA_---0LE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0LD1RG_1RE0LA_1RF0RA_---0RE_0RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_16 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD0RB_0RD0LE_1LA0RD_0RG---_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LF_1RD0LB_0LD0RE_1RA0LD_0LG---_1LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_17 : ~halts (TM_from_str "1RB0LC_0LA1LB_0RD1LC_1RE0LE_1LA1RF_1RD0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RB_0LD1RC_1LE0RE_1RA1LF_1LD0LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_18 : ~halts (TM_from_str "1RB0LC_0LA1LB_1LD0LE_0RE---_0RG1RF_1RE0RB_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RB_1RD0RE_0LE---_0LG1LF_1LE0LB_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5180_19 : ~halts (TM_from_str "1RB0LC_0LB1RC_1LA1LD_0LE0LD_1RE0RF_0RG---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_1RA1RD_0RE0RD_1LE0LF_0LG---_0RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_20 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RC_1LE0LF_1RG1LA_0RE0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0LC_1RE0RF_1LG1RA_0LE0RC_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_21 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1LA_1LE0LD_0RB1LF_0LE1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1RA_1RE0RD_0LB1RF_0RE1RG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5180_22 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_0LE0LF_0RA1LG_0LE1LA_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_0RE0RF_0LA1RG_0RE1RA_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_23 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LE_0LE0RF_0LA1LC_1RG---_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RE_0RE0LF_0RA1RC_1LG---_0LC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5180_24 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB0LD_1RC0LC_1RF0RA_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB0RD_1LC0RC_1LF0LA_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
