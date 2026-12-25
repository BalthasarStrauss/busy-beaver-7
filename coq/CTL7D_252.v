(* CTL7D_252.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 252) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_00 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1RC_1LA1LD_0RG1RF_1LD0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1LC_1RA1RD_0LG1LF_1RD0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_01 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LF0RD_0LE1LG_1RC1RE_---1LA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_1RF0LD_0RE1RG_1LC1LE_---1RA_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_02 : ~halts (TM_from_str "1RB0LC_0LC0RF_0LE1LD_1LB---_1LA0RA_0RA1RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_0RE1RD_1RB---_1RA0LA_0LA1LG_1LE1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_03 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LD1LD_0LE---_1LF0RC_1LA0RA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_1RD1RD_0RE---_1RF0LC_1RA0LA_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_04 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LF1RD_1LE0RC_1LA0RA_0LD---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_1RF1LD_1RE0LC_1RA0LA_0RD---_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_05 : ~halts (TM_from_str "1RB0LC_0LC0RG_1RE1LD_0LC1LC_0RA1LF_---1RA_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_1LE1RD_0RC1RC_0LA1RF_---1LA_1LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_06 : ~halts (TM_from_str "1RB0LC_0LC1LD_1RC0RD_1LE0RF_0LB0LG_0RA0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RD_1LC0LD_1RE0LF_0RB0RG_0LA0RE_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_07 : ~halts (TM_from_str "1RB0LC_0LC1LD_1RE1LA_1LG1LB_0RF0LD_1LC1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RD_1LE1RA_1RG1RB_0LF0RD_1RC1LC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_08 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LF0RD_1LE1RG_1LF---_1LG1LA_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_1RF0LD_1RE1LG_1RF---_1RG1RA_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_09 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LD1LC_0RA1RG_1RF0LE_1RD---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_0RD1RC_0LA1LG_1LF0RE_1LD---_0RA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_10 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LD1LC_1RA1RD_1LF0RF_1RG1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_0RD1RC_1LA1LD_1RF0LF_1LG1RE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_11 : ~halts (TM_from_str "1RB0LC_0LC1RE_0RG0LD_1LA0RA_0RF0RD_1LG0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_0LG0RD_1RA0LA_0LF0LD_1RG0LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_12 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA0LD_1RC0RF_0RD0LC_0RG---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RA0RD_1LC0LF_0LD0RC_0LG---_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_13 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA0LD_1RC0RF_0RD0LE_0RG---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RA0RD_1LC0LF_0LD0RE_0LG---_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_14 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA0LD_1RC0RF_0RD1LG_0RG---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RA0RD_1LC0LF_0LD1RG_0LG---_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_15 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LF1LD_1LE1LD_0RA0RF_1RG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RF1RD_1RE1RD_0LA0LF_1LG0RA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_16 : ~halts (TM_from_str "1RB0LC_0LC1RE_1RG1LD_1LE1LD_1RF0LC_---0RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1LG1RD_1RE1RD_1LF0RC_---0LG_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_17 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LE0LD_1LB0RB_1RF0LA_1RC1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LG_1RE0RD_1RB0LB_1LF0RA_1LC1LD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_18 : ~halts (TM_from_str "1RB0LC_0RC---_0LD0LD_1RE0LG_1RF1LE_1LD0RE_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_0RD0RD_1LE0RG_1LF1RE_1RD0LE_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_19 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RE_1LE1LG_1RF0LD_1RG0RE_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_0RD1LE_1RE1RG_1LF0RD_1LG0LE_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_20 : ~halts (TM_from_str "1RB0LC_0RC---_0RD0LF_1RE1RA_1RF1RA_1LG0LF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_0LD0RF_1LE1LA_1LF1LA_1RG0RF_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_252_21 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RD_1LE0LA_1RF0LC_0RA0RG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LD_1RE0RA_1LF0RC_0LA0LG_0RE0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_22 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_1LE1LF_0RD0LB_0LA0RG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_1RE1RF_0LD0RB_0RA0LG_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_252_23 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1LE_0LA1RA_1RF1LF_1RG0RG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD1RE_0RA1LA_1LF1RF_1LG0LG_0LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_252_24 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LA_0LE0RF_1LA1LC_1LE0RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RA_0RE0LF_1RA1RC_1RE0LG_1LC0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
