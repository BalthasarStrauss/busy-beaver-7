(* CTL7D_4041.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4041) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_00 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LA1RA_1LE0RC_1LF---_0LB1LE_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RA1LA_1RE0LC_1RF---_0RB1RE_0RB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_01 : ~halts (TM_from_str "1RB0RD_1LC1LG_1LA1RA_1RE0LE_0RF1LG_1LC0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1RA1LA_1LE0RE_0LF1RG_1RC0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LA0LD_1RE0LF_0LB1LD_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RA0RD_1LE0RF_0RB1RD_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_03 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_1RF0LE_0LG0LD_0RC0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LA_1LF0RE_0RG0RD_0LC0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_04 : ~halts (TM_from_str "1RB0RD_1RC0LA_1RD1LG_1LE1RA_0LF0LA_1LC0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RA_1LD1RG_1RE1LA_0RF0RA_1RC0RE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_05 : ~halts (TM_from_str "1RB0RD_1RC0LB_1RD1LC_1RE1LB_0LD1RF_0LA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1LD1RC_1LE1RB_0RD1LF_0RA0LG_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_06 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA---_1LE0LF_1LD1RD_1LG0LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA---_1RE0RF_1RD1LD_1RG0RG_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_07 : ~halts (TM_from_str "1RB0RD_1RC0RE_0LD1LE_1RG0LC_1LF0LD_1LA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_0RD1RE_1LG0RC_1RF0RD_1RA0RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_08 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD0RG_1RF0LE_1LC1LD_0LF0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1RD0LG_1LF0RE_1RC1RD_0RF0LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_09 : ~halts (TM_from_str "1RB0RD_1RC1LA_1LD0LB_---1RE_1RF1LE_1RG1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RA_1RD0RB_---1LE_1LF1RE_1LG1RG_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_10 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_1RA0LE_1LD0LD_0RG---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_1LA0RE_1RD0RD_0LG---_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_11 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD0RA_1RE1LD_1RA0LF_1LD0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0RD0LA_1LE1RD_1LA0RF_1RD0RE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_12 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD1LE_1LE1RC_1RF0LC_1RG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD1RE_1RE1LC_1LF0RC_1LG0LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_13 : ~halts (TM_from_str "1RB0RE_0LC0LD_---1LA_1LC1LE_1LF0LD_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RD_---1RA_1RC1RE_1RF0RD_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4041_14 : ~halts (TM_from_str "1RB0RE_0LC0LG_0RC1LD_1RA1LE_0RF1RA_1LF0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_0LC1RD_1LA1RE_0LF1LA_1RF0RB_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4041_15 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RC_0RD0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LC_0LD0RG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_16 : ~halts (TM_from_str "1RB0RE_0LC0RG_---1LD_1LE0LB_0LF0LD_1LA0RD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_---1RD_1RE0RB_0RF0RD_1RA0LD_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_17 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0LA_0LE1LD_1RF0LF_1RC0LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD0RA_0RE1RD_1LF0RF_1LC0RG_0RB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4041_18 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD1LF_1RE1RG_0LC1RA_0LC1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1LD1RF_1LE1LG_0RC1LA_0RC1RC_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_19 : ~halts (TM_from_str "1RB0RE_0RC0LD_0RD1RG_1LD1RA_1RC0LF_1LE0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_0LD1LG_1RD1LA_1LC0RF_1RE0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_20 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RF_1LE0LG_0LF0LD_1LA1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LF_1RE0RG_0RF0RD_1RA1RA_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_21 : ~halts (TM_from_str "1RB0RE_0RC1RC_1LD0LA_1RB0LE_1RF0LD_1RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LC_1RD0RA_1LB0RE_1LF0RD_1LB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_22 : ~halts (TM_from_str "1RB0RE_1LC---_0RC0LD_0LE1LE_1LF1RF_1RA1RG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0LC0RD_0RE1RE_1RF1LF_1LA1LG_1RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_23 : ~halts (TM_from_str "1RB0RE_1LC---_0RC1RD_1RG1LA_0LF1LE_1RC0LD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0LC1LD_1LG1RA_0RF1RE_1LC0RD_1RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4041_24 : ~halts (TM_from_str "1RB0RE_1LC---_1RD1LB_0RA0RE_1LF1RD_1LG0LF_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LD1RB_0LA0LE_1RF1LD_1RG0RF_0RC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
