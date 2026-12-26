(* CTL7D_2338.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2338) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_00 : ~halts (TM_from_str "1RB1LF_1LC0LE_0RD1LD_1LB1LE_1RA0RG_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_0LD1RD_1RB1RE_1LA0LG_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD0LC_0LE0LA_1LA1RE_1LG1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD0RC_0RE0RA_1RA1LE_1RG1RD_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RD0LC_1LA---_1LA1RE_1LC1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LD0RC_1RA---_1RA1LE_1RC1RG_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RD0LC_0RE---_1LA1RE_1LC1LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LD0RC_0LE---_1RA1LE_1RC1RG_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_04 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LD0LB_0RE0LA_1RF0RA_0RG0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1RD0RB_0LE0RA_1LF0LA_0LG0LC_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_05 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_1RE1LE_1RA0LD_1RG0RG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_1LE1RE_1LA0RD_1LG0LG_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_06 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LE_0LE0RF_0LF0LA_1RG0LC_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RE_0RE0LF_0RF0RA_1LG0RC_0LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_07 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RE_1RE0LF_0LD0RG_1LG0LA_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LE_1LE0RF_0RD0LG_1RG0RA_1LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2338_08 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD0RE_---1LB_1RG0RA_1RA0LE_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD0LE_---1RB_1LG0LA_1LA0RE_0LF0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_09 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RC_1LE0LA_0RB0LB_1LF1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LC_1RE0RA_0LB0RB_1RF1RG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_10 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1RE_0RE1RG_1LB1RB_1RB0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD1LE_0LE1LG_1RB1LB_1LB0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_11 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD1RC_0RE0RC_0LF1LF_1LB1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD1LC_0LE0LC_0RF1RF_1RB1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LA_1RE1LA_1LF0RG_0LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RA_1LE1RA_1RF0LG_0RA0RF_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_13 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD1LC_0RE0RG_1LA1RE_---1LG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RF_1LD1RC_0LE0LG_1RA1LE_---1RG_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_14 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_1LG0LE_1LA1RC_1RD0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_1RG0RE_1RA1LC_1LD0RC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_15 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0RA_1LA0LA_1RD---_1RG1LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0LA_1RA0RA_1LD---_1LG1RG_0RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_16 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD1LC_1LE1RA_1LA1LD_0LG0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD1RC_1RE1LA_1RA1RD_0RG0LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_17 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0RF_1LE0LE_0LA0LD_0RG1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD0LF_1RE0RE_0RA0RD_0LG1LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_18 : ~halts (TM_from_str "1RB1LG_0LC0LA_0LE1LD_1LB0RA_1RF0LC_0RE0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_0RE1RD_1RB0LA_1LF0RC_0LE0LD_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2338_19 : ~halts (TM_from_str "1RB1LG_0LC0RF_0RE1RD_0RB0LC_1LA---_1LE1RB_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_0LE1LD_0LB0RC_1RA---_1RE1LB_0RD0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2338_20 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LA1LC_1RB1RE_1LF0RA_---1LC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1RA1RC_1LB1LE_1RF0LA_---1RC_0RE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_21 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LA1LD_0LC0RF_1LC---_0RA1RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1RA1RD_0RC0LF_1RC---_0LA1LG_1RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_22 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RG_1LE1RC_0LA1LF_1LE0LE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LG_1RE1LC_0RA1RF_1RE0RE_0RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_23 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD1LF_1LE1RG_---0LA_1LD0LB_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD1RF_1RE1LG_---0RA_1RD0RB_0LF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2338_24 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD1RE_1LB1LD_---0RF_1RG1RF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD1LE_1RB1RD_---0LF_1LG1LF_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
