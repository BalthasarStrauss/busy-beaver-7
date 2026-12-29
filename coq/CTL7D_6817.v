(* CTL7D_6817.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6817) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_00 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0LC_1RE0RA_0RB0RF_---1LA_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0RC_1LE0LA_0LB0LF_---1RA_1RA0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_01 : ~halts (TM_from_str "1RB1LD_0LB0RC_0RD---_1RE1RG_1LA0LF_1RD1LA_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB0LC_0LD---_1LE1LG_1RA0RF_1LD1RA_0LF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6817_02 : ~halts (TM_from_str "1RB1LD_0LC0RG_0RA0LD_1LE---_0LF1RB_1LA1RB_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_0LA0RD_1RE---_0RF1LB_1RA1LB_1RD0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_03 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LB1RD_1LA1LF_---0LD_0LA1RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RB1LD_1RA1RF_---0RD_0RA1LG_0LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_04 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0RF_1RB1LG_1LF0RA_---0LD_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0LF_1LB1RG_1RF0LA_---0RD_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6817_05 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1LC_1RE1RB_1LA0LE_0RA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1RC_1LE1LB_1RA0RE_0LA0LG_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_06 : ~halts (TM_from_str "1RB1LD_1LB0LC_1RD1RE_1RA0RB_1LC0RF_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0RC_1LD1LE_1LA0LB_1RC0LF_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_07 : ~halts (TM_from_str "1RB1LD_1LC---_1LD1RC_1RG1LE_1LA0RF_1RE1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RD1LC_1LG1RE_1RA0LF_1LE1LE_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_08 : ~halts (TM_from_str "1RB1LD_1LC0LA_0RD1RA_---0LE_1LF0RG_1RG0LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_0LD1LA_---0RE_1RF0LG_1LG0RF_1RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_09 : ~halts (TM_from_str "1RB1LD_1LC1LA_0RE0RB_1LC0LB_---1RF_1RG0RE_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_0LE0LB_1RC0RB_---1LF_1LG0LE_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6817_10 : ~halts (TM_from_str "1RB1LD_1LC1LB_1LD0LB_0RE1RF_---1RF_0RA1RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1RD0RB_0LE1LF_---1LF_0LA1LG_1RC1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_11 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RD0LB_0RD1RE_0RA1RF_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1LD0RB_0LD1LE_0LA1LF_0LG1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_12 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RF_0LE0LD_0RA1RG_0RF0RA_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LF_0RE0RD_0LA1LG_0LF0LA_1LG0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_13 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1LF_0LE0RE_1LB1LG_0LG0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD1RF_0RE0LE_1RB1RG_0RG0LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_14 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA1RE_1LA1RE_---0RF_1RG0LC_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0RA1LE_1RA1LE_---0LF_1LG0RC_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1LA_0LE1LE_1RF0LD_1LC0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1LD1RA_0RE1RE_1LF0RD_1RC0LG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_16 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD0LD_0LE0RE_1LA0LF_1LD---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_0LD0RD_0RE0LE_1RA0RF_1RD---_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_17 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RE1LA_0RE---_1RF1RG_1LA0LC_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1LE1RA_0LE---_1LF1LG_1RA0RC_0LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_18 : ~halts (TM_from_str "1RB1LE_0RC0LA_0RD0RD_1RE---_1RF1LG_1LA0RA_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_0LD0LD_1LE---_1LF1RG_1RA0LA_0RE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_19 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LF_1LD1LA_---0LF_0LG1RB_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RF_1RD1RA_---0RF_0RG1LB_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_20 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1LC_1LE1RA_0RE0LF_1RG0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1RC_1RE1LA_0LE0RF_1LG0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6817_21 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LF0LD_0RE1LA_1LB1RG_0RF1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_0RF0RD_0LE1RA_1RB1LG_0LF1LE_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_22 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LB1LD_1RA0RA_1RB1RE_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RB1RD_1LA0LA_1LB1LE_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_23 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LC1LD_1RE0RA_1RB1RE_---0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RC1RD_1LE0LA_1LB1LE_---0LG_0LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6817_24 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LD1LB_1RA0LB_0LG0RF_0RA1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_0RD1RB_1LA0RB_0RG0LF_0LA1LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
