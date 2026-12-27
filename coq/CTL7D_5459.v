(* CTL7D_5459.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5459) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_00 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD1RB_1LE0RD_1LA---_1RF0LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD1LB_1RE0LD_1RA---_1LF0RD_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_01 : ~halts (TM_from_str "1RB1LG_0LC1RC_1LA0RD_1LE1RB_1LF---_0RB0LA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LC_1RA0LD_1RE1LB_1RF---_0LB0RA_1RC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_02 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0LA_1LD1RE_0RA1LB_0LA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0RA_1RD1LE_0LA1RB_0RA0RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_03 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD---_1LE1LD_0RD1LF_0LF1RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD---_1RE1RD_0LD1RF_0RF1LA_1LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_04 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0RC_0LE0LF_0RA0LC_1LA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0LC_0RE0RF_0LA0RC_1RA1LB_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1RD_1LF1RE_0RD1RG_0LA0LF_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1LD_1RF1LE_0LD1LG_0RA0RF_0RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5459_06 : ~halts (TM_from_str "1RB1LG_1LC1LB_0RG0LD_0RE0LC_1LF---_1RA1RF_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_0LG0RD_0LE0RC_1RF---_1LA1LF_1LD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_07 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RE0LD_0RG0LB_0RF---_0LA1RD_0RC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_08 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LG1LD_0RE0LF_1RA1RE_1LD0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RG1RD_0LE0RF_1LA1LE_1RD0LB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RC_1RG1LE_1LA1LF_1LB0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD1LC_1LG1RE_1RA1RF_1RB0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_10 : ~halts (TM_from_str "1RB1RA_0LC0LG_0LE1LD_0LB0LD_0RE1LF_1RG---_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RG_0RE1RD_0RB0RD_0LE1RF_1LG---_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5459_11 : ~halts (TM_from_str "1RB1RA_0LC0RA_---1LD_0RE0LF_1RA1LE_1LG0LD_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_---1RD_0LE0RF_1LA1RE_1RG0RD_0LB1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5459_12 : ~halts (TM_from_str "1RB1RA_0LC1LE_0LD1LC_1RA0LF_0RG0RA_1RF1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RE_0RD1RC_1LA0RF_0LG0LA_1LF1LE_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_13 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LD1LF_0LE1LA_0LD1RA_1LG---_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LB_1RD1RF_0RE1RA_0RD1LA_1RG---_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_14 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD1RF_0LE0LC_0RA1RB_1LD0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD1LF_0RE0RC_0LA1LB_1RD0LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_15 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RA_1LE0LD_1LF1RF_0RA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_1RD0LA_1RE0RD_1RF1LF_0LA0RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_16 : ~halts (TM_from_str "1RB1RA_1LC0LA_1RF1LD_1LA1LE_0LG0LC_0RA0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RA_1LF1RD_1RA1RE_0RG0RC_0LA0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5459_17 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE0LD_0RB0LC_0RA1LF_---0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE0RD_0LB0RC_0LA1RF_---0LG_1LA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LC1LD_1LE0LF_1LF0RB_1LA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RC1RD_1RE0RF_1RF0LB_1RA1LG_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_19 : ~halts (TM_from_str "1RB1RA_1LC1LB_0LD0LB_0RE0LC_0RF---_1RA0RG_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_0RD0RB_0LE0RC_0LF---_1LA0LG_1LG1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_20 : ~halts (TM_from_str "1RB1RA_1LC1LE_---1RD_1RF0LE_0LG0RD_1LB0RA_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_---1LD_1LF0RE_0RG0LD_1RB0LA_0LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_21 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA1LC_1LE0RB_0RD1LF_1RG---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_1RA1RC_1RE0LB_0LD1RF_1LG---_0RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_22 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD---_1LF1LE_1RG0LD_0RB1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD---_1RF1RE_1LG0RD_0LB1RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5459_23 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1LC_0RB1LE_0RA0LF_1LE0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1RC_0LB1RE_0LA0RF_1RE0RF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5459_24 : ~halts (TM_from_str "1RB1RA_1RC1LE_0LD0RA_---0LE_1LG1LF_0RB0LB_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RE_0RD0LA_---0RE_1RG1RF_0LB0RB_0LC0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
