(* CTL7D_3676.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3676) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3676_00 : ~halts (TM_from_str "1RB1LD_1LC1LG_0RD1RC_0RE0RA_1RF0LF_1LG---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_0LD1LC_0LE0LA_1LF0RF_1RG---_0RA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_01 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RF1RA_---0LE_0RB0LA_---0RC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_1LF1LA_---0RE_0LB0RA_---0LC_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1LG0LC_1RF0LE_1RF0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1RG0RC_1LF0RE_1LF0LB_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_03 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LA0LA_0RG0RF_0RC0LE_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RA0RA_0LG0LF_0LC0RE_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_1LE1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_1RE1LB_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_05 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RD1RD_1LA0LA_0RG1LF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LD1LD_1RA0RA_0LG1RF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3676_06 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0LE_1LD0RC_0LF1RF_0RG1LF_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD0RE_1RD0LC_0RF1LF_0LG1RF_0RA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_07 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LA1RF_1LB1RE_---1LA_1RG0RC_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_0RA1LF_1RB1LE_---1RA_1LG0LC_1LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_08 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB1LA_0LE0RE_1RF0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RB1RA_0RE0LE_1LF0RF_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD---_1LE1LA_1RF0LD_0RD0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD---_1RE1RA_1LF0RD_0LD0LG_1LF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_10 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RB_1LB0RA_1LB0LF_1LG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LB_1RB0LA_1RB0RF_1RG0LC_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_11 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0RG_1RE1RB_1LA1LD_1LA1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD0LG_1LE1LB_1RA1RD_1RA1RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_0LA0LE_0LF0LC_1LB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_0RA0RE_0RF0RC_1RB1RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LC_1LF0RE_---1LC_1RG1RE_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RC_1RF0LE_---1RC_1LG1LE_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3676_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_0LC1LG_0RB1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_1RE0RA_0RC1RG_0LB1LB_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_15 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD1RE_1RE0LA_1LA0RF_1RA1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RD1LE_1LE0RA_1RA0LF_1LA1LD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_16 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LA_---0LE_0LF1LA_0RG0LF_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RA_---0RE_0RF1RA_0LG0RF_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_17 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RE_0RF0LA_0RF1RB_0LC0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LE_0LF0RA_0LF1LB_0RC0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_18 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RE_1LA0LA_0RD0RF_1RA1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LE_1RA0RA_0LD0LF_1LA1RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA1LF_1LA1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_0RA1RF_1RA1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3676_20 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RD_0RB1RE_0RF0LA_0LA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA0LD_0LB1LE_0LF0RA_0RA0LG_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3676_21 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RD_0RB1RE_0RF0LA_0LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA0LD_0LB1LE_0LF0RA_0RA1LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_22 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RB_0RE0LD_1LF0RG_1RF1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LB_0LE0RD_1RF0LG_1LF1RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_23 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LD1RF_1LA0LE_1LD0RA_1RG0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RD1LF_1RA0RE_1RD0LA_1LG0RE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3676_24 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_---1LE_1LF0LG_0LA1LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_---1RE_1RF0RG_0RA1RE_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
