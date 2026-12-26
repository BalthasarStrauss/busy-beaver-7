(* CTL7D_1902.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1902) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1902_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LF0LD_1RA0LC_0RD0RG_1RE0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RF0RD_1LA0RC_0LD0LG_1LE0RD_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LF0LD_1RE---_0RB0RC_1RA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RF0RD_1LE---_0LB0LC_1LA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1902_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LG0LD_1LA0RD_0RF---_1RC0RC_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RG0RD_1RA0LD_0LF---_1LC0LC_0RG0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1902_03 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_0LC1LD_1RA0RG_---0RA_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LA0RD_0RC1RD_1LA0LG_---0LA_0LA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1RG_1LA0RD_---1LG_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LA0RD_1RA1LG_1RA0LD_---1RG_0LC1RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA1LD_0LC---_0RA0RB_1LG0LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LA1RD_0RC---_0LA0LB_1RG0RF_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RB0LD_1LC0LG_1RA1RF_0RC---_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LB0RD_1RC0RG_1LA1LF_0LC---_1LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LC_1LE0RE_1RA1LD_---0RG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LD0RC_1RE0LE_1LA1RD_---0LG_0RB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_08 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RE1LD_1LC0LC_0RD0RA_0RG1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LE1RD_1RC0RC_0LD0LA_0LG1RD_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RE1LD_1LC0LC_0RD0RA_1RG1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LE1RD_1RC0RC_0LD0LA_1LG1RD_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RF0LD_1LE1LB_1LC0LE_1RG0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LF0RD_1RE1RB_1RC0RE_1LG0LC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RF0LD_1LE1LE_1LC0LE_1RG0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LF0RD_1RE1RE_1RC0RE_1LG0LC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RF0LD_1RE0LE_0RB1LG_1LF0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LF0RD_1LE0RE_0LB1RG_1RF0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_13 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RG1LD_1LA1LC_---0LA_0RG0LC_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LG1RD_1RA1RC_---0RA_0LG0RC_1RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_14 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LD0LC_1RD1LE_1LG0RA_0RB0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_0RD0RC_1LD1RE_1RG0LA_0LB0LA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_15 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LD0LC_1RD1LE_1LG0RB_0RB0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_0RD0RC_1LD1RE_1RG0LB_0LB0LA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_16 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LF1LD_1LE1LD_0RB1RE_0RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_0RF1RD_1RE1RD_0LB1LE_0LA0RG_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_17 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LF1RD_1LE1LD_0RB1RE_0RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_0RF1LD_1RE1RD_0LB1LE_0LA0RG_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_18 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LD0LB_1RE1LB_0RF1RE_1LG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1RD0RB_1LE1RB_0LF1LE_1RG0LA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_19 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_20 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LD1RC_1LE1LD_1RA0LE_1RG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1RD1LC_1RE1RD_1LA0RE_1LG0LE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_21 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LD1RC_1LE1LD_1RA0LE_1RG0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1RD1LC_1RE1RD_1LA0RE_1LG0LE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_22 : ~halts (TM_from_str "1RB1RF_1LC1RF_1RB1LD_0RE0LC_---1LB_0RA0RG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1LB1RD_0LE0RC_---1RB_0LA0LG_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_23 : ~halts (TM_from_str "1RB1RF_1LC1RF_1RB1LD_1LE0LC_1RF1LC_0LD0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1LB1RD_1RE0RC_1LF1RC_0RD0LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1902_24 : ~halts (TM_from_str "1RB1RF_1LC1RF_1RD0LD_1RE0LC_0LA0RF_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1LD0RD_1LE0RC_0RA0LF_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
