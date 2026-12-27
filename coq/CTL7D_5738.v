(* CTL7D_5738.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5738) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_00 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0RG_0LE1RF_1LF1LE_0RC0LA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD0LG_0RE1LF_1RF1RE_0LC0RA_0RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_01 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LA0RB_1LE1RB_---1LF_1LG1RB_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RA0LB_1RE1LB_---1RF_1RG1LB_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_02 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LE_0RB1LC_1RF0LG_0LD1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RE_0LB1RC_1LF0RG_0RD1LE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_03 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1LD_0RE0RA_1LA1RD_1RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RA1RD_0LE0LA_1RA1LD_1LA1LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_04 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LA0RB_1RG1LE_1LF1LD_1RD1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1RA0LB_1LG1RE_1RF1RD_1LD1LC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_05 : ~halts (TM_from_str "1RB0LD_0LC1RD_---1RD_0RE0LG_0RF1LE_1LF1LA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_---1LD_0LE0RG_0LF1RE_1RF1RA_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_06 : ~halts (TM_from_str "1RB0LD_0RC0RA_0RD---_1RE1LD_1RF0LB_1LG1RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_0LD---_1LE1RD_1LF0RB_1RG1LA_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_07 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LA_1LE0LB_1RF0LC_1RD1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1RA_1RE0RB_1LF0RC_1LD1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_08 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RC_0LE1LF_1RG0RF_0LA1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LC_0RE1RF_1LG0LF_0RA1RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_09 : ~halts (TM_from_str "1RB0LD_0RC1LA_1RD---_0LE0RF_0RB1LE_0RG1LD_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RA_1LD---_0RE0LF_0LB1RE_0LG1RD_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_10 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1RB_1LE0LF_0LF0RA_0RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RD_1RD1LB_1RE0RF_0RF0LA_0LB1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_11 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD0RD_1LB0RF_0LB0LG_0LC0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1LD0LD_1RB0LF_0RB0RG_0RC0RA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_12 : ~halts (TM_from_str "1RB0LD_1LC0LB_0LD1LB_0RE1RF_1RA0RG_0LE0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RB_0RD1RB_0LE1LF_1LA0LG_0RE0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD1RC_0RE0LA_0RB1RE_0LD1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD1LC_0LE0RA_0LB1LE_0RD1LG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5738_14 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LC0LD_1LA1RG_0RF---_1LB0LD_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0RC0RD_1RA1LG_0LF---_1RB0RD_0LG0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_15 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD1RA_0RC0LE_0LA1LD_1RD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD1LA_0LC0RE_0RA1RD_1LD0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_16 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0RG1RA_1LE0RF_---0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0LG1LA_1RE0LF_---0LC_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_17 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_0LA0LC_0LE0RF_0RG---_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LG_0RA0RC_0RE0LF_0LG---_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_18 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD---_1LA1LD_0RF1LE_1RG0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1LD---_1RA1RD_0LF1RE_1LG0RE_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_19 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RB_1LG1LE_1LF0LA_1LB0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1LB_1RG1RE_1RF0RA_1RB0LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_20 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RC_0LB1LE_1RG1LA_---0RC_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LC_0RB1RE_1LG1RA_---0LC_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_21 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA1RC_0RD1RE_1LB0RF_1LG0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA1LC_0LD1LE_1RB0LF_1RG0RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_22 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LC1LD_1LE0RB_1RA1LF_0LA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RC1RD_1RE0LB_1LA1RF_0RA0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_0RD0LC_0RE1LD_1LF1RA_0LG0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0LD0RC_0LE1RD_1RF1LA_0RG0RB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5738_24 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_0RE1LF_0RF0RE_1LB1LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_0LE1RF_0LF0LE_1RB1RG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
