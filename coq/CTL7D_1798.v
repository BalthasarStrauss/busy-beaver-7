(* CTL7D_1798.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1798) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_00 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LE0LD_0LB0RF_0RA1LG_0RA1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1RE0RD_0RB0LF_0LA1RG_0LA1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1798_01 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LE1LD_0LB1LB_0RA1RE_---1RG_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1RE1RD_0RB1RB_0LA1LE_---1LG_0LE1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1798_02 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LE1LD_1RD1LB_0RA1RE_---1RG_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1RE1RD_1LD1RB_0LA1LE_---1LG_0LE1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_03 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LE1LD_1RE0RG_1RA1LB_---0RD_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1RE1RD_1LE0LG_1LA1RB_---0LD_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_04 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LF1LD_1LE1LA_1RA0RG_0RE0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1RF1RD_1RE1RA_1LA0LG_0LE0RD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_05 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA0LD_1LE0LE_0RB1LD_1RG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA0RD_1RE0RE_0LB1RD_1LG---_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_06 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA0LD_1LE0LG_0RB0LF_1RE1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA0RD_1RE0RG_0LB0RF_1LE1LC_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_07 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA0LD_1LE0LG_0RB1LA_1RE1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA0RD_1RE0RG_0LB1RA_1LE1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_08 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA0LD_1LE0LG_0RB1RA_1LA1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA0RD_1RE0RG_0LB1LA_1RA1LE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_09 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA0LD_1LE0LG_0RB1RA_1RE---_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA0RD_1RE0RG_0LB1LA_1LE---_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_10 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA1LD_1LE0LC_0LC0RC_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA1RD_1RE0RC_0RC0LC_1LG0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_11 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA1LD_1LE0LC_0LC1LB_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA1RD_1RE0RC_0RC1RB_1LG0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_12 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA1LD_1LE0LC_0LC1LD_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA1RD_1RE0RC_0RC1RD_1LG0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_13 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA1LD_1LE0LC_1RC0RC_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA1RD_1RE0RC_1LC0LC_1LG0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_14 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA1LD_1LE0LC_1RC1LB_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA1RD_1RE0RC_1LC1RB_1LG0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_15 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA1LD_1LE0LC_1RC1LD_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA1RD_1RE0RC_1LC1RD_1LG0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_16 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA1LD_1LE0LC_1RE1LD_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA1RD_1RE0RC_1LE1RD_1LG0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_17 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA1RD_1RC1LE_1LG0LD_0RC1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA1LD_1LC1RE_1RG0RD_0LC1RC_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_18 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA1RD_1RC1LE_1LG0LD_0RC1LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA1LD_1LC1RE_1RG0RD_0LC1RE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_19 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RE0LD_0LB0LG_1LF1RE_0RB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LE0RD_0RB0RG_1RF1LE_0LB1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_20 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RE1LD_0LB1LG_---0RF_1LC1RF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LE1RD_0RB1RG_---0LF_1RC1LF_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_21 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RF0LD_1LE0LG_0RB1RA_1RE1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LF0RD_1RE0RG_0LB1LA_1LE1RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1798_22 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RG0LD_1RE1LA_1RD---_0RC1RB_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LG0RD_1LE1RA_1LD---_0LC1LB_0RB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1798_23 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RG0LD_1RE1LA_1RD---_0RC1RB_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LG0RD_1LE1RA_1LD---_0LC1LB_1RF0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1798_24 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1LB_0RD1LE_1LF---_1LG0RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD1RB_0LD1RE_1RF---_1RG0LA_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
