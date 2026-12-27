(* CTL7D_4729.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4729) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1LE_1LG0RB_1LC0LF_1LE0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1RE_1RG0LB_1RC0RF_1RE0LA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_01 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RE_---1LC_1RB0LF_1LG1LF_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LE_---1RC_1LB0RF_1RG1RF_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_02 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LE_1LE1RD_1LC0RF_1RG1RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0LD0RE_1RE1LD_1RC0LF_1LG1LE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_03 : ~halts (TM_from_str "1RB1LE_1LC---_1RE0LD_0LE1LG_0RC0RF_1LD1RF_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LE0RD_0RE1RG_0LC0LF_1RD1LF_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RD0LC_1RA1RF_---1LA_1LE1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LD0RC_1LA1LF_---1RA_1RE1RG_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_05 : ~halts (TM_from_str "1RB1LE_1LC1RG_---0LD_0LE0RA_0LF1LG_1LG0LB_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_---0RD_0RE0LA_0RF1RG_1RG0RB_1RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4729_06 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RB_0RB0LA_0LF0LD_1LG1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LB_0LB0RA_0RF0RD_1RG1RB_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_07 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD1RG_1LE1LD_1LF0LE_1RB0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0RD1LG_1RE1RD_1RF0RE_1LB0RD_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4729_08 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD0RG_1RF0LE_0LE1RD_0RB0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD0LG_1LF0RE_0RE1LD_0LB0LF_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_09 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RA_1RE0LD_1LC0RC_1LD0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LA_1LE0RD_1RC0LC_1RD0RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_10 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LG_0RE1RB_1LF---_1LA0LB_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RG_0LE1LB_1RF---_1RA0RB_1RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_11 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RC1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LA_0RE0RD_1RA1RE_0LC1LB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4729_12 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LC1LD_0RA0LE_1RA0LD_---1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_1RC1RD_0LA0RE_1LA0RD_---1RG_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_13 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RB1LD_0LE0LC_1RA0LF_0RB0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LB1RD_0RE0RC_1LA0RF_0LB0RG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_14 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LD0LC_1RE1LD_0RB1RE_1RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_0RD0RC_1LE1RD_0LB1LE_1LA1RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_15 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD0LF_1LE0LG_1LA1LC_0RB0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD0RF_1RE0RG_1RA1RC_0LB0RE_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_16 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RG0LD_0LE0LC_1RF---_0LB0LF_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LG0RD_0RE0RC_1LF---_0RB0RF_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_17 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD1RA_1LB1LE_1LF0LD_1RG0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD1LA_1RB1RE_1RF0RD_1LG0LC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_18 : ~halts (TM_from_str "1RB1RD_1LC---_1RD1LC_1RG0LE_1RF1LE_0LC0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LD1RC_1LG0RE_1LF1RE_0RC0LD_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_19 : ~halts (TM_from_str "1RB1RD_1LC1LD_0LB1LA_1RF1RE_1LB0RE_---1RG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_0RB1RA_1LF1LE_1RB0LE_---1LG_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_20 : ~halts (TM_from_str "1RB1RE_1LC0RG_---1LD_1RA1LB_1RA0LF_0RE1LF_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_---1RD_1LA1RB_1LA0RF_0LE1RF_0RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_21 : ~halts (TM_from_str "1RB1RE_1RC0LC_0LD1LF_0RE1LB_1RA0LD_0LG1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_0RD1RF_0LE1RB_1LA0RD_0RG1RD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_22 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD1RA_1LA0LE_1RF0LD_0RC0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD1LA_1RA0RE_1LF0RD_0LC0LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_23 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0RE_0LE0LD_1LB1RA_0LG0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0LE_0RE0RD_1RB1LA_0RG0RB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4729_24 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD1LC_1LE1RA_1RA1LE_1RD0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_0LD1RC_1RE1LA_1LA1RE_1LD0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
