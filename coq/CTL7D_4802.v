(* CTL7D_4802.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4802) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_00 : ~halts (TM_from_str "1RB0LB_1LC1LF_---0LD_1RE0LA_1LE1RF_0RD0RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_---0RD_1LE0RA_1RE1LF_0LD0LG_1RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_01 : ~halts (TM_from_str "1RB0LB_1LC1LG_0RC1LD_1LE0LA_1RF0RE_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_0LC1RD_1RE0RA_1LF0LE_1RA1LE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_02 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_1LC0LF_1RD0RG_1LD0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LA1RD_1RC0RF_1LD0LG_1RD0LC_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1RE0LG_0RF---_1RA1RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1LE0RG_0LF---_1LA1LE_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_04 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0RG_1LC0LE_0LF0RF_1LD---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RB0LG_1RC0RE_0RF0LF_1RD---_0LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_05 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD1RB_1LE0RG_1LB1LE_1RD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1LD1LB_1RE0LG_1RB1RE_1LD1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_06 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD1RE_1LE1LF_0RB0LF_---0LA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1LD1LE_1RE1RF_0LB0RF_---0RA_1RC0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_07 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD0RE_0RE1LA_---1RF_1LF0LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RC_1RD0LE_0LE1RA_---1LF_1RF0RG_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_08 : ~halts (TM_from_str "1RB0LB_1RC1LD_1RD1LA_1LA0RE_1RG1RF_0LG0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1LD1RA_1RA0LE_1LG1LF_0RG0LB_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_09 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD0RB_0RE1RG_0RF1RC_1LA1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RB_1LD0LB_0LE1LG_0LF1LC_1RA1LF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4802_10 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0RD_1LB1RE_0RD0RF_0RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA0LD_1RB1LE_0LD0LF_0LA0LG_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_11 : ~halts (TM_from_str "1RB0LC_0LC0RD_1RF1LA_1RE0RF_1RF---_1LC0RG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1LF1RA_1LE0LF_1LF---_1RC0LG_0RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_12 : ~halts (TM_from_str "1RB0LC_0LC0RG_0LF0RD_0LE---_1LF0RA_1LA1LF_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_0RF0LD_0RE---_1RF0LA_1RA1RF_1LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_13 : ~halts (TM_from_str "1RB0LC_0LC1LC_1RD1LB_1RE1LF_1RG0RA_---0LB_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RC_1LD1RB_1LE1RF_1LG0LA_---0RB_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_14 : ~halts (TM_from_str "1RB0LC_0LC1RA_1RE1LD_1LA1LC_---0RF_1RG1RF_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_1LE1RD_1RA1RC_---0LF_1LG1LF_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4802_15 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD0RC_1LE1RB_1LA0LE_1RB0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1LD0LC_1RE1LB_1RA0RE_1LB0LG_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4802_16 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RE0RD_1RE---_1LF1RB_1LA0LF_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LG_1LE0LD_1LE---_1RF1LB_1RA0RF_1LB0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_17 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA0LE_1RE0RF_1LC1RF_1LA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RA0RE_1LE0LF_1RC1LF_1RA1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_18 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0LG_1LE0RF_1LA1LD_1LB1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0RG_1RE0LF_1RA1RD_1RB1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_19 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0LG_1LE0RF_1LA1LD_1LC1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0RG_1RE0LF_1RA1RD_1RC1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_20 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LC_1LE0RG_1LA0LF_0RB---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RC_1RE0LG_1RA0RF_0LB---_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_21 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LF_1LE0RG_1LA0RC_1LD---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RF_1RE0LG_1RA0LC_1RD---_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_22 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LF_1LE0RG_1LA0RC_1LD---_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RF_1RE0LG_1RA0LC_1RD---_1RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4802_23 : ~halts (TM_from_str "1RB0LC_0RC1LD_0LD0RD_1LA0LE_0RF1RC_1RG---_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RD_0RD0LD_1RA0RE_0LF1LC_1LG---_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4802_24 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RE_1LE0RC_1RG0LF_1LA0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LE_1RE0LC_1LG0RF_1RA0RF_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
