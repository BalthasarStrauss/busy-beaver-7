(* CTL7D_6884.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6884) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_00 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD---_1LE0RB_1LA1LD_0LG0RB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD---_1RE0LB_1RA1RD_0RG0LB_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_01 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RA_1LE0RD_1RF1LE_0LF1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LA_1RE0LD_1LF1RE_0RF1RB_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_02 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LE0RD_1LB0RC_1RF0LE_1LB0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1RE0LD_1RB0LC_1LF0RE_1RB0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_03 : ~halts (TM_from_str "1RB1LG_0LC1RE_1RD1LC_0RF0LB_0RD1RE_1LF1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1LD1RC_0LF0RB_0LD1LE_1RF1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_04 : ~halts (TM_from_str "1RB1LG_0LC1RE_1RD1LC_0RF0LB_0RD1RE_1LF1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1LD1RC_0LF0RB_0LD1LE_1RF1RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6884_05 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RF0LD_0RE0LE_1LF---_1LA0RF_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_1LF0RD_0LE0RE_1RF---_1RA0LF_1RC0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_06 : ~halts (TM_from_str "1RB1LG_0RC0LC_0LD0RD_1LE0LG_0RF1LC_---1RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_0RD0LD_1RE0RG_0LF1RC_---1LA_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_07 : ~halts (TM_from_str "1RB1LG_1LC0LA_0LA1LD_1RE---_1LC1RF_1LF0RE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0RA1RD_1LE---_1RC1LF_1RF0LE_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_08 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_0RE1LF_0RE1RC_1RB0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD1RA_0LE1RF_0LE1LC_1LB0RG_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_09 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LD1LC_1RE---_1RF0RE_1RB0LA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_0RD1RC_1LE---_1LF0LE_1LB0RA_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_10 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LF0LD_1RE1LC_0RB0LA_0RC1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RF0RD_1LE1RC_0LB0RA_0LC1LA_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_11 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RB_1RE1LF_1LE0RD_0LA0LF_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0LB_1LE1RF_1RE0LD_0RA0RF_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_12 : ~halts (TM_from_str "1RB1LG_1RC0LB_0RD---_0LD1RE_1LB1RF_1RG0RF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_0LD---_0RD1LE_1RB1LF_1LG0LF_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_13 : ~halts (TM_from_str "1RB1LG_1RC0LB_0RD---_0LE1RE_1LB1RF_1RG0RF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_0LD---_0RE1LE_1RB1LF_1LG0LF_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_14 : ~halts (TM_from_str "1RB1LG_1RC0LD_0RD0LF_0LE0RE_1LF0LG_1RC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_0LD0RF_0RE0LE_1RF0RG_1LC0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_15 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LB1RA_1LE1RE_0RF1LB_---1RD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_0RB1LA_1RE1LE_0LF1RB_---1LD_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_16 : ~halts (TM_from_str "1RB1LG_1RC1LA_1RD0LC_1LE1RF_1RB0RD_1LF1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1LD0RC_1RE1LF_1LB0LD_1RF1LE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6884_17 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RD1LC_0RA0LE_1LB1LE_---0LG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_1LD1RC_0LA0RE_1RB1RE_---0RG_1LD0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_18 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LE1LD_1RB1LF_1RA1RD_1LG0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_1RE1RD_1LB1RF_1LA1LD_1RG0RD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_19 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LE0RD_1LB---_1RF0LG_1LD1RA_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_1RE0LD_1RB---_1LF0RG_1RD1LA_0RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_20 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD0RD_1LD1LE_1RA1LB_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD0LD_1RD1RE_1LA1RB_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_21 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RA_1LD1LE_1LB1LB_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LA_1RD1RE_1RB1RB_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_22 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RA_1LD1LE_1RC1LB_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LA_1RD1RE_1LC1RB_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6884_23 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RA_1LE1LB_1RA1LD_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LA_1RE1RB_1LA1RD_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6884_24 : ~halts (TM_from_str "1RB1RA_0RC0RC_1LD0RB_0LD1LE_1RE0LF_---0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LC_1RD0LB_0RD1RE_1LE0RF_---0RG_1LG0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
