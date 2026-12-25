(* CTL7D_412.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 412) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_00 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LC_1RE0LC_0RC1RF_1RC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RC_1LE0RC_0LC1LF_1LC0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_01 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1RD_0RB1RE_1RC1RD_---1LG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA1LD_0LB1LE_1LC1LD_---1RG_0LC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_02 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1RD_0RB1RE_1RC1RG_---1LG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA1LD_0LB1LE_1LC1LG_---1RG_0LC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_03 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LD0LC_1RE0LD_1RB0RA_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RD0RC_1LE0RD_1LB0LA_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_04 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE1LA_---1RE_1RF0RA_1LC0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE1RA_---1LE_1LF0LA_1RC0LG_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_05 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE1LA_---1RE_1RF0RA_1LC0RG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE1RA_---1LE_1LF0LA_1RC0LG_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_06 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE1LA_0RB0RC_0LA0LG_0RC1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE1RA_0LB0LC_0RA0RG_0LC1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_07 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LG0RB_1RE1LD_1LA0RG_0LA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RG0LB_1LE1RD_1RA0LG_0RA1RE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_412_08 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RD0LB_0RG1RE_1LA1RB_0RB1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1LD0RB_0LG1LE_1RA1LB_0LB1RB_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1LA0LB_0RA1RF_1LC0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE0RD_1RA0RB_0LA1LF_1RC0LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1LA0LB_0RA1RF_1LC0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE0RD_1RA0RB_0LA1LF_1RC0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1LA0LB_0RA1RF_1LC0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE0RD_1RA0RB_0LA1LF_1RC0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RF0LD_0RE---_0RB0RC_1LA0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LF0RD_0LE---_0LB0LC_1RA0RG_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_0RE0LG_1LB0RA_1RA1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0RD_0LE0RG_1RB0LA_1LA1LC_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA1RD_1LB1LD_0RB1RA_0LB1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA1LD_1RB1RD_0LB1LA_0RB1RG_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_15 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LB0RD_1LA1LD_---0RC_1RF1RG_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RB0LD_1RA1RD_---0LC_1LF1LG_0RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_16 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LB0RD_1LA1LD_1RG0RC_1RE1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RB0LD_1RA1RD_1LG0LC_1LE1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_412_17 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LD_0RE0LA_0RB0RA_1RE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RD_0LE0RA_0LB0LA_1LE1RG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_412_18 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LD_0RE0LA_0RB0RA_1RE1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RD_0LE0RA_0LB0LA_1LE1RG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_19 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LD_1RA0LC_0RF0RD_0LD1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RD_1LA0RC_0LF0LD_0RD1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_20 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD1LC_0RB1RA_0RD0RB_0LD0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD1RC_0LB1LA_0LD0LB_0RD0RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_21 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LF1LD_1RB1LC_---0RC_0RG0LA_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RF1RD_1LB1RC_---0LC_0LG0RA_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_22 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LF1LD_1RE1LC_---0RC_0RG0LA_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RF1RD_1LE1RC_---0LC_0LG0RA_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_412_23 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LC0LA_1RF0RG_0RA1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1LB0RD_1RC0RA_1LF0LG_0LA1RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_412_24 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB0LD_1LC0LF_0RA1RF_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1LB0RD_1RC0RF_0LA1LF_1LE1LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
