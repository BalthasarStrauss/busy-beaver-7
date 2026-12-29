(* CTL7D_6391.v — 24 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6391) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LB1LG_0RF---_0RA0LD_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE1RD_1RB1RG_0LF---_0LA0RD_1RF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_01 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE1LD_---1LF_1LG0LA_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE1RD_---1RF_1RG0RA_0LG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_02 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0RG_0LE---_1LE1LF_1LE0LA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0LG_0RE---_1RE1RF_1RE0RA_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_03 : ~halts (TM_from_str "1RB1RC_0RC1LE_0LC1RD_0RE0RD_1LC1LF_1LA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_0RC1LD_0LE0LD_1RC1RF_1RA1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_04 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1RE1LF_1RA0LC_0LE1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1LE1RF_1LA0RC_0RE1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6391_05 : ~halts (TM_from_str "1RB1RD_1LC---_1RE1RA_1RE1LF_0RF1LE_1RG0RC_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LE1LA_1LE1RF_0LF1RE_1LG0LC_1RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_06 : ~halts (TM_from_str "1RB1RD_1LC0LA_0LC1RA_1LE---_0RF0RE_0RB0LG_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_0RC1LA_1RE---_0LF0LE_0LB0RG_1RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_07 : ~halts (TM_from_str "1RB1RD_1LC1LE_1LG1RA_1LD0LC_0RF0RE_0RB0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1RG1LA_1RD0RC_0LF0LE_0LB0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_08 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC1RA_1RE---_0RB0RE_1LG1LE_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC1LA_1LE---_0LB0LE_1RG1RE_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_09 : ~halts (TM_from_str "1RB1RD_1LC1RE_0LG1RA_1LD1LB_0RF0RE_0RB0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_0RG1LA_1RD1RB_0LF0LE_0LB0RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6391_10 : ~halts (TM_from_str "1RB1RE_0RC0LF_0RD0RC_1RE1LF_1LF1RG_1LC1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0LD0LC_1LE1RF_1RF1LG_1RC1RA_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_11 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1LC_0RE0LD_1RF0RA_1RG0LA_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD1RC_0LE0RD_1LF0LA_1LG0RA_1LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_12 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LF0LD_1RA0RD_1LF0RB_1LG---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RF0RD_1LA0LD_1RF0LB_1RG---_1RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_13 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0LF_1LD1LA_0RB0RE_1LG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD0RF_1RD1RA_0LB0LE_1RG1LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_14 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0LA_0LC1RC_1RF---_1LG1RA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD0RA_0RC1LC_1LF---_1RG1LA_1RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_15 : ~halts (TM_from_str "1RB1RF_0LC0LB_0RG1LD_0RE1LB_1LF0RF_1RG---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_0LG1RD_0LE1RB_1RF0LF_1LG---_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_16 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD0RG_1LE0LA_0LC0RA_---1RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD0LG_1RE0RA_0RC0LA_---1LG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_17 : ~halts (TM_from_str "1RB1RF_1LC---_0RF1LD_1LE0LG_0LC0RF_1RE1RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LF1RD_1RE0RG_0RC0LF_1LE1LA_0LB0RD") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_18 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_1LB0RG_0LC0RA_1RG---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_1RB0LG_0RC0LA_1LG---_1LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_19 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LC_1RE0RG_1RF1RD_1RA0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD0RC_1LE0LG_1LF1LD_1LA0RA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_20 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RB0LC_1LE1LD_1RA1RE_0LD0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0LB0RC_1RE1RD_1LA1LE_0RD0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_21 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RF_1LE1LA_0LC1LD_---1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1LD1LF_1RE1RA_0RC1RD_---1LG_0LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_22 : ~halts (TM_from_str "1RB1RF_1RC1RC_1RD1RB_1LE1LD_0RF0LE_1RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LC_1LD1LB_1RE1RD_0LF0RE_1LA0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6391_23 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_1LE1LG_1RF1LB_---0RD_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF0RD_1RE1RG_1LF1RB_---0LD_0RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
