(* CTL7D_1577.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1577) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_00 : ~halts (TM_from_str "1RB1RD_1RC0RC_1LA1RB_1RE1RD_0LF1LE_---1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_1RA1LB_1LE1LD_0RF1RE_---1RG_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_01 : ~halts (TM_from_str "1RB1RD_1RC0RC_1LA1RC_---1RE_1RF0RA_1LG1LF_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_1RA1LC_---1LE_1LF0LA_1RG1RF_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1577_02 : ~halts (TM_from_str "1RB1RD_1RC0RC_1LD0RA_1LG0LE_0LG0LF_1RE1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_1RD0LA_1RG0RE_0RG0RF_1LE1RC_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1577_03 : ~halts (TM_from_str "1RB1RD_1RC0RC_1LD1RC_1LE0RA_1LF0LC_0LG0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_1RD1LC_1RE0LA_1RF0RC_0RG0RE_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_04 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LA0LG_0RA0LE_---1LF_0LC0LF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1RA0RG_0LA0RE_---1RF_0RC0RF_0RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_05 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LD---_0RA0LE_0RE1LF_1LG0LC_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1RD---_0LA0RE_0LE1RF_1RG0RC_0LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_06 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LD---_0RA0LE_0RE1LF_1LG1LD_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1RD---_0LA0RE_0LE1RF_1RG1RD_1LG0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_07 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LD1RG_0RA0LE_0RE1LF_0LC---_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1RD1LG_0LA0RE_0LE1RF_0RC---_1RG0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_08 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LD1RG_0RA0LE_0RE1LF_0LC0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1RD1LG_0LA0RE_0LE1RF_0RC0RF_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_09 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LD1RG_1LE0LE_1RF0LD_1RA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1RD1LG_1RE0RE_1LF0RD_1LA0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_10 : ~halts (TM_from_str "1RB1RD_1RC0RD_1RD1LA_1LE1RA_0LA0LF_0RE1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1LD1RA_1RE1LA_0RA0RF_0LE1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_11 : ~halts (TM_from_str "1RB1RD_1RC0RD_1RD1LA_1LE1RA_0LA0LF_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1LD1RA_1RE1LA_0RA0RF_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_12 : ~halts (TM_from_str "1RB1RD_1RC0RD_1RD1LA_1LE1RA_0LA0LF_1RC1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1LD1RA_1RE1LA_0RA0RF_1LC1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_13 : ~halts (TM_from_str "1RB1RD_1RC0RD_1RD1LA_1LE1RA_1LE0LF_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1LD1RA_1RE1LA_1RE0RF_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_14 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LE1LC_0LA1RF_0LF0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RE1RC_0RA1LF_0RF0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_15 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LE1LC_0LA1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RE1RC_0RA1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_16 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LE1LC_0LA1RF_0RE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RE1RC_0RA1LF_0LE0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_17 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LE1LC_0LA1RF_0RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RE1RC_0RA1LF_0LE0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_18 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_19 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_20 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_21 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LE1LC_0LA1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RE1RC_0RA1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_22 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LF1LC_---1LF_0LA1RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RF1RC_---1RF_0RA1LG_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_23 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LF1LC_0LA1RF_0LA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RF1RC_0RA1LF_0RA1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1577_24 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LG1LC_---1LF_0RG0RC_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RG1RC_---1RF_0LG0LC_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
