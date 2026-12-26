(* CTL7D_2159.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2159) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_00 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_---0LE_1LA1LF_0LA0LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD0LA_---0RE_1RA1RF_0RA0RG_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_01 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD1RC_0LF1LE_1RC0LD_1LG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD1LC_0RF1RE_1LC0RD_1RG0LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_02 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD1RG_1RA0LE_0LC1LF_0RF0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD1LG_1LA0RE_0RC1RF_0LF0LA_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_03 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD1RB_1LE0LD_0LF0LD_1RA1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_0LD1LB_1RE0RD_0RF0RD_1LA1RF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_04 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0LD_1RE1LC_0RF1RA_---1RC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0RD_1LE1RC_0LF1LA_---1LC_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2159_05 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0LE_0LD0LC_1LF0RE_1RA1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0RE_0RD0RC_1RF0LE_1LA1LB_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_06 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0LE_1RF0LC_1LF1LC_1RA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0RE_1LF0RC_1RF1RC_1LA0LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2159_07 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RA_1LE0LC_1RA0LF_1RC---_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0LA_1RE0RC_1LA0RF_1LC---_0RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2159_08 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RA_1LE0RE_1RA1LF_0LC---_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0LA_1RE0LE_1LA1RF_0RC---_0RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_09 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RE_1LE0LD_0LF1LE_1RA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0LE_1RE0RD_0RF1RE_1LA1LF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_10 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD---_1LE0RA_1LF0LE_0RA0LD_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD---_1RE0LA_1RF0RE_0LA0RD_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_11 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_12 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_13 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_14 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_15 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_16 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_17 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_18 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LD---_0LE1LD_1RF0LA_0RA0LG_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_0RD---_0RE1RD_1LF0RA_0LA0RG_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_19 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0LE_1RF0LC_1LC0LE_1LB0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD0RE_1LF0RC_1RC0RE_1RB0LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2159_20 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0LE_1RF0LC_1LC1RB_1LB0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD0RE_1LF0RC_1RC1LB_1RB0LA_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_21 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD0LE_0RA0RC_1RC1LF_---0LA_0RG1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_22 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RF_1LA0LE_1LF1RC_1RA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD0LF_1RA0RE_1RF1LC_1LA0RF_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_23 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RF_1RA0LE_1LB1LE_0LD1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD0LF_1LA0RE_1RB1RE_0RD1RB_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2159_24 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1LC_0RE1LE_1RF0LE_1RA0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1RC_0LE1RE_1LF0RE_1LA0LC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
