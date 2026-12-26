(* CTL7D_1294.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1294) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_00 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LD1LC_1RE0LA_0RF1RG_---1RA_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RD1RC_1LE0RA_0LF1LG_---1LA_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_01 : ~halts (TM_from_str "1RB1LG_1LC1RD_0RB1RB_1LE1RA_---1LF_1LA0LB_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0LB1LB_1RE1LA_---1RF_1RA0RB_0RE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_02 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RA0LD_1RE0RF_0RC---_0LF0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1LA0RD_1LE0LF_0LC---_0RF0RG_0LC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_03 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RE1LA_0RF0RC_0LC---_1LG0RG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1LE1RA_0LF0LC_0RC---_1RG0LG_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_04 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1LA1RF_1RF1RG_0RA0LC_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_---0RD_1RA1LF_1LF1LG_0LA0RC_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_05 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1RE0LF_1RB0RD_1LA1LF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_---0RD_1LE0RF_1LB0LD_1RA1RF_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_06 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1RD1LB_---0RF_1LC1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1LD1RB_---0LF_1RC1LG_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_07 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD1LC_0RA0LC_1RA0RF_1LC1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD1RC_0LA0RC_1LA0LF_1RC1LA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_08 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD1LD_1LA0LF_0RB1RE_0RE0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD1RD_1RA0RF_0LB1LE_0LE0RA_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_09 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RA0RD_1LA1LD_0RB0LF_---0LC_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0LA0LD_1RA1RD_0LB0RF_---0RC_0RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_10 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RE1LD_1LC0LA_0RF0LC_---0RA_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0LE1RD_1RC0RA_0LF0RC_---0LA_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_11 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RE1LD_1LC0LA_0RF0LC_---0RA_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0LE1RD_1RC0RA_0LF0RC_---0LA_1LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_12 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD0LC_1LA1LD_1RA0RF_1RE1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD0RC_1RA1RD_1LA0LF_1LE1RA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_13 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LF0LD_1RE0LE_0RB1LG_1RA0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RF0RD_1LE0RE_0LB1RG_1LA0LD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1294_14 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RD1LB_---0RE_1RG1LF_1RA0RC_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1LD1RB_---0LE_1LG1RF_1LA0LC_0LF0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_15 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RD1LD_0LB1RA_1LA0RF_1LA0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1LD1RD_0RB1LA_1RA0LF_1RA0LC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1294_16 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RF0LD_0LE0LB_1LC1RA_0RA1RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1LF0RD_0RE0RB_1RC1LA_0LA1LC_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_17 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RF0LD_1RE0LE_0RB1LG_1RA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1LF0RD_1LE0RE_0LB1RG_1LA1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_18 : ~halts (TM_from_str "1RB1LG_1LC1RF_---1LD_0LE0RC_1LA1RB_1LF0RE_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_---1RD_0RE0LC_1RA1LB_1RF0LE_0LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_19 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LA1LD_0LE0LC_1LF0RA_0RE1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_0RA1RD_0RE0RC_1RF0LA_0LE1RE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_20 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LF0LD_0RE0RE_1LB1RA_1RD0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_0RF0RD_0LE0LE_1RB1LA_1LD0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_21 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_0LE0LF_1RE0RF_1RA0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_0RE0RF_1LE0LF_1LA0RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_22 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_1LG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_23 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LE1RD_1LA0RB_---0LF_1RA1RD_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RE1LD_1RA0LB_---0RF_1LA1LD_0RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1294_24 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RB0LD_1LE0LF_1LA1LC_1RC0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LB0RD_1RE0RF_1RA1RC_1LC0LC_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
