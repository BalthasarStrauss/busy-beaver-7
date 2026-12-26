(* CTL7D_2233.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2233) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_00 : ~halts (TM_from_str "1RB0LG_1LC---_1RF1LD_0RE1LA_1LC0RF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LF1RD_0LE1RA_1RC0LF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_01 : ~halts (TM_from_str "1RB0LG_1LC0LC_1LD1LB_1RE0RF_1RF1RD_1RA0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RC_1RD1RB_1LE0LF_1LF1LD_1LA0LF_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_02 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LE1LD_1LB1LF_1RA0LA_0LE0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RE1RD_1RB1RF_1LA0RA_0RE0LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2233_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RC1LD_0LE1LG_1RA1LF_---0LA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0LC1RD_0RE1RG_1LA1RF_---0RA_1LE0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_04 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LA_0RE0LE_1LF1RA_1RE---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1RA_0LE0RE_1RF1LA_1LE---_0RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_05 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LA_1RE1RB_1RF---_1RB0LF_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1RA_1LE1LB_1LF---_1LB0RF_0RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF0LD_1LE1RD_0RB1LA_1RD---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF0RD_1RE1LD_0LB1RA_1LD---_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF0RD_1LA1LD_0RB1LA_1RB---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF0LD_1RA1RD_0LB1RA_1LB---_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1RD_1LA1LD_0RB1LA_0RG---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1LD_1RA1RD_0LB1RA_0LG---_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0RC_1LA0LC_1RC1RF_0RC0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0LC_1RA0RC_1LC1LF_0LC0LB_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_0RB1LA_0LC0RD_1LA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1RD_0LB1RA_0RC0LD_1RA0RC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_1LA1LD_0RB1LA_0RC---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1RD_1RA1RD_0LB1RA_0LC---_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1RD_1LA1LD_0RB1LA_0RC---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1LD_1RA1RD_0LB1RA_0LC---_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_13 : ~halts (TM_from_str "1RB0LG_1LC1LD_1LA0RD_0LE1LD_1RF1LA_0RC0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1RA0LD_0RE1RD_1LF1RA_0LC0RB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RF1LD_0RE1LA_---1RC_1LE0RC_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LF1RD_0LE1RA_---1LC_1RE0LC_0RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_15 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_1RE0LA_1RB0RB_1RG1RF_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_1LE0RA_1LB0LB_1LG1LF_0LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_16 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0LE1LC_1LF1RB_0LA1LA_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LC_0RE1RC_1RF1LB_0RA1RA_0RD0LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2233_17 : ~halts (TM_from_str "1RB0LG_1RC0LG_1RD1LE_0RE---_1LB0RF_1RA1RE_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_1LD1RE_0LE---_1RB0LF_1LA1LE_1RE0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_18 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD1RF_0LF1LE_1RC0LD_0RA1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD1LF_0RF1RE_1LC0RD_0LA1LA_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_19 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD1LA_1LE0LF_1RB0LD_1LB1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1LD1RA_1RE0RF_1LB0RD_1RB1RD_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_20 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD1RF_0RF1RE_1RD---_1LG1RB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD1LF_0LF1LE_1LD---_1RG1LB_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_21 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD1RA_1LE0RB_1LF1LA_---0LE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD1LA_1RE0LB_1RF1RA_---0RE_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_22 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD0RA_1RE---_1LF1LG_1RC0LA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1LD0LA_1LE---_1RF1RG_1LC0RA_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_23 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD0RA_1LE0RE_0LF---_1LA0LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0LD0LA_1RE0LE_0RF---_1RA0RG_1RB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2233_24 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0RB_0RE0LE_1LF0LA_1LD---_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0LB_0LE0RE_1RF0RA_1RD---_0LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
