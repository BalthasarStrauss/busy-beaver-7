(* CTL7D_2286.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2286) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_00 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RF_1LE0LA_1LE1LC_0LB1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0LF_1RE0RA_1RE1RC_0RB1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_01 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RF_1RB0LE_1LF1RD_0LG---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LF_1LB0RE_1RF1LD_0RG---_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2286_02 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD0RG_1LE---_1LA0LC_1RE0RA_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0RD0LG_1RE---_1RA0RC_1LE0LA_0LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_03 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD1RE_1LE---_1LA0LC_1LD0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0RD1LE_1RE---_1RA0RC_1RD0LG_0LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2286_04 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_0LE---_1RA1LA_0LA1LF_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LB_0RE---_1LA1RA_0RA1RF_0RA1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_05 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD0LC_1LE0RB_0LF---_1LF0LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_0LD0RC_1RE0LB_0RF---_1RF0RA_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_06 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RA_0LE0LC_1LF1LD_1LA1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LA_0RE0RC_1RF1RD_1RA1RC_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2286_07 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0RD_0RE1LA_1LF1RE_---0LB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD0LD_0LE1RA_1RF1LE_---0RB_0RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_08 : ~halts (TM_from_str "1RB0LG_0RC1RD_0RD0RF_0LD0RE_1LF1RB_1LA---_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_0LD0LF_0RD0LE_1RF1LB_1RA---_0LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_09 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RB_1LE---_0LA1RC_1LG0RE_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LB_1RE---_0RA1LC_1RG0LE_0LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_10 : ~halts (TM_from_str "1RB0LG_1LC0LF_0RA0RD_0LF0LE_1LA---_1RC1LD_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0LA0LD_0RF0RE_1RA---_1LC1RD_0LF0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA1LD_1RE---_1LB0RF_0LE1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA1RD_1LE---_1RB0LF_0RE1LG_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RB1LD_1RE---_1LB1LF_0LE1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LB1RD_1LE---_1RB1RF_0RE1LG_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE1LD_0LC1LG_0RF1RA_---1RE_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE1RD_0RC1RG_0LF1LA_---1LE_0LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_14 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LF1RD_1LB0LE_---1LD_1RA0RG_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RF1LD_1RB0RE_---1RD_1LA0LG_1LF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2286_15 : ~halts (TM_from_str "1RB0LG_1LC1LB_0RF1LD_0RE1LF_1RC0LB_1RA0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_0LF1RD_0LE1RF_1LC0RB_1LA0RE_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_16 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0LD_0LE0RF_1RA0LA_1LB1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0RD_0RE0LF_1LA0RA_1RB1LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_17 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LE1LA_0RB0RE_1LF0LC_0RC---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RE1RA_0LB0LE_1RF0RC_0LC---_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_18 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RD0LB_0RE0RC_1LF0RB_1LA1LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LD0RB_0LE0LC_1RF0LB_1RA1RF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_19 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD1LC_0RE1RD_0LF1RA_0LA---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LD1RC_0LE1LD_0RF1LA_0RA---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_20 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LA1LD_0LE1LC_1RF0LE_1RA1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RA1RD_0RE1RC_1LF0RE_1LA1RE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_21 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1LG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1RG---_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_22 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RA1LD_1LE0LD_0RB0LA_0RF1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LA1RD_1RE0RD_0LB0RA_0LF1LC_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RD1RC_0RB1LE_0LC1LE_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LD1LC_0LB1RE_0RC1RE_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2286_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_1LC0LC_1RA0LB_0RG---_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LE0RD_1RC0RC_1LA0RB_0LG---_1LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
