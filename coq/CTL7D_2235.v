(* CTL7D_2235.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2235) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_00 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LG1LD_1LE0LC_0LF1LD_1LB---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RG1RD_1RE0RC_0RF1RD_1RB---_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2235_01 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD---_1RA0LE_1LD0LB_0LG0RD_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD---_1LA0RE_1RD0RB_0RG0LD_1LC1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_02 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0LE_1RE1LA_1LC0LE_1RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_0LD0RE_1LE1RA_1RC0RE_1LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_03 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1LG_0LF0LE_0RB1LF_1RA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD1RG_0RF0RE_0LB1RF_1LA0RD_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_04 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD1RG_1LE1LF_0LF0LD_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_1LD1LG_1RE1RF_0RF0RD_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_05 : ~halts (TM_from_str "1RB0RB_0RC0LB_1RD0LD_1RE0LG_1LF1LA_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RB_1LD0RD_1LE0RG_1RF1RA_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_06 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD0LA_1LE1RA_1LC0LF_0LE0RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_1LD0RA_1RE1LA_1RC0RF_0RE0LF_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_07 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD0RA_1LE0LF_1RC1LD_0LG---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD0LA_1RE0RF_1LC1RD_0RG---_0LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2235_08 : ~halts (TM_from_str "1RB0RB_0RC1RE_1LD1LF_1RB0LA_1LC0RG_0LC1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LE_1RD1RF_1LB0RA_1RC0LG_0RC1RC_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_09 : ~halts (TM_from_str "1RB0RB_0RC1RF_0LD1LA_1LD0LE_1RA0LF_1RA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_0RD1RA_1RD0RE_1LA0RF_1LA0LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_10 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD0LC_1LE0RC_0RA1LA_0RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_1RD0RC_1RE0LC_0LA1RA_0LG0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_11 : ~halts (TM_from_str "1RB0RB_1LC---_0LA1RD_0RG1LE_0RB0LF_1RD0LD_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_0RA1LD_0LG1RE_0LB0RF_1LD0RD_0RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_12 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LA0LD_1RE0LE_0RB1LG_0RD0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RA0RD_1LE0RE_0LB1RG_0LD0LC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_13 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LC0LD_1RE0LF_0RA0RG_1RD1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RC0RD_1LE0RF_0LA0LG_1LD1LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_14 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RD0RC_1LE1RA_0RD1LF_0LD1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LD0LC_1RE1LA_0LD1RF_0RD1RG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_15 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RC0LD_0LC0RE_1RF---_0RA1LC_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1LC0RD_0RC0LE_1LF---_0LA1RC_0RA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_16 : ~halts (TM_from_str "1RB0RB_1LC1LC_1LA0LD_1RE0LE_0RF0LG_1LC1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RC_1RA0RD_1LE0RE_0LF0RG_1RC1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_17 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LA0LD_1RE0LG_0RF1RB_---1RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RA0RD_1LE0RG_0LF1LB_---1LG_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_18 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RC0LD_1LE1LG_1LF0LB_1RA---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0LC0RD_1RE1RG_1RF0RB_1LA---_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_19 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LG1LD_1RE1LF_1RA0LE_1RA0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0RG1RD_1LE1RF_1LA0RE_1LA0RC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_20 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1LD_0LE1LF_1LC0LE_1LG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA1RD_0RE1RF_1RC0RE_1RG0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_21 : ~halts (TM_from_str "1RB0RB_1LC1RC_---0RD_0LF1RE_1RD1LG_1LE1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_---0LD_0RF1LE_1LD1RG_1RE1RF_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_22 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD0LC_1LE1LF_1RA1RG_0LE0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RD0RC_1RE1RF_1LA1LG_0RE0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_23 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1RE0LE_0RB1LG_0RF0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_1LE0RE_0LB1RG_0LF0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2235_24 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LE_0RB0LG_1LG1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RE_0LB0RG_1RG1RC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
