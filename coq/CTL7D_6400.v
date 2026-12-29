(* CTL7D_6400.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6400) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6400_00 : ~halts (TM_from_str "1RB1LC_1LC1LD_---0RB_0RE0LG_1RF1RE_1LD1LA_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RD_---0LB_0LE0RG_1LF1LE_1RD1RA_0RA0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_01 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD1RF_0RA0LE_0LE1RA_1LG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_1RD1LF_0LA0RE_0RE1LA_1RG---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_02 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA1RB_1LE0RB_1RF0LC_0RG1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA1LB_1RE0LB_1LF0RC_0LG1LF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_03 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1LF_1LG0RE_1RD0RC_0LD---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA1RF_1RG0LE_1LD0LC_0RD---_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6400_04 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0LG_---0RB_1RF1RE_1LG1LA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA0RG_---0LB_1LF1LE_1RG1RA_0LE0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RC_0LE0LB_0RG1LF_0LA0LC_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LC_0RE0RB_0LG1RF_0RA0RC_1RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_0LD0RD_1LA1RD_0LF1LG_1RG---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_0RD0LD_1RA1LD_0RF1RG_1LG---_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_07 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RD1LD_1RE0LA_1LB1RF_0RG1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0LD1RD_1LE0RA_1RB1LF_0LG1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD1LF_1LC1LA_0LB---_1RF1RG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0RD1RF_1RC1RA_0RB---_1LF1LG_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_09 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LC0LD_0LD1RA_0RF0RE_0RG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RC0RD_0RD1LA_0LF0LE_0LG0RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_10 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD1LA_0LD1RA_0RC0RE_---1LG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD1RA_0RD1LA_0LC0LE_---1RG_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_11 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD1LB_0LD1RA_0RC0RE_0LG1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD1RB_0RD1LA_0LC0LE_0RG1RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_12 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RB_0LE0LD_0RF0LA_0RB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD1LB_0RE0RD_0LF0RA_0LB0RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6400_13 : ~halts (TM_from_str "1RB1LF_0LC---_0RG1LD_1RE1LC_1RF1RE_1RG0LA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_0LG1RD_1LE1RC_1LF1LE_1LG0RA_1LA0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_14 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0LA_1LE0RC_0LA0RE_0LG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA0RA_1RE0LC_0RA0LE_0RG0RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_15 : ~halts (TM_from_str "1RB1LF_0RC1LG_0RD0LE_1LE1LF_0RA0LB_1RD1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_0LD0RE_1RE1RF_0LA0RB_1LD1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_16 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1RD_1LE1RC_0LF1LB_1LG0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1LD_1RE1LC_0RF1RB_1RG0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_17 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RF0LD_1LE1LA_0RD1LB_1RB0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LF0RD_1RE1RA_0LD1RB_1LB0LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_18 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LE0LD_0RA0RB_1RF0LC_0LG1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RE0RD_0LA0LB_1LF0RC_0RG1LB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_19 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD1LB_0RE0RC_1LF---_0LF1RB_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_0LD1RB_0LE0LC_1RF---_0RF1LB_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_20 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD1RF_1LD1LE_1LA0RC_---0RC_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD1LF_1RD1RE_1RA0LC_---0LC_0RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6400_21 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RE_---0LE_0LE1RF_1RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LE_---0RE_0RE1LF_1LG---_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_22 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE1LD_1RE---_0LC0LF_1LG0RA_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE1RD_1LE---_0RC0RF_1RG0LA_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6400_23 : ~halts (TM_from_str "1RB1RA_1LC0RD_---1LD_1LE0LF_0RE1LF_0RA0LG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_---1RD_1RE0RF_0LE1RF_0LA0RG_1RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6400_24 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LD_1LA1LC_1LF1RG_1LF0RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD0RD_1RA1RC_1RF1LG_1RF0LD_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
