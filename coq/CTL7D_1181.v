(* CTL7D_1181.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1181) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_00 : ~halts (TM_from_str "1RB1LF_0LC1LE_1RA1RD_1LB0RC_0LB1LC_---1LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RE_1LA1LD_1RB0LC_0RB1RC_---1RG_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_01 : ~halts (TM_from_str "1RB1LF_0LC1LG_0LC1LD_1RE0RB_1RA0RF_1RD1LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RG_0RC1RD_1LE0LB_1LA0LF_1LD1RF_0RF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_02 : ~halts (TM_from_str "1RB1LF_0LC1LG_1LD1LB_0RE1RF_0LA0RF_1RD0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RG_1RD1RB_0LE1LF_0RA0LF_1LD0RB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_03 : ~halts (TM_from_str "1RB1LF_0LC1LG_1LE1LD_1LC0RC_1RA1LB_0RD1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RG_1RE1RD_1RC0LC_1LA1RB_0LD1LF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_04 : ~halts (TM_from_str "1RB1LF_0LC1RA_---1LD_0LE1LA_0LF0RA_0LG0RE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LA_---1RD_0RE1RA_0RF0LA_0RG0LE_1RA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1181_05 : ~halts (TM_from_str "1RB1LF_0LC1RA_0LD1LC_1RE0LG_0RA---_1LD0RB_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LA_0RD1RC_1LE0RG_0LA---_1RD0LB_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_06 : ~halts (TM_from_str "1RB1LF_0LC1RA_1LE1LD_1LB1RF_1RA0LG_0RB0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LA_1RE1RD_1RB1LF_1LA0RG_0LB0LD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_07 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RG1LD_0RB1LE_1LA1LC_1RB0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LA_1LG1RD_0LB1RE_1RA1RC_1LB0RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_08 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RG1LD_0RB1LE_1LA1LC_1RF0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LA_1LG1RD_0LB1RE_1RA1RC_1LF0RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_09 : ~halts (TM_from_str "1RB1LF_0LC1RB_0LD1LC_1RE0LE_1RA0LF_0RG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LB_0RD1RC_1LE0RE_1LA0RF_0LG0LA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_10 : ~halts (TM_from_str "1RB1LF_0LC1RB_1LE1RD_0RC1LB_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LB_1RE1LD_0LC1RB_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1181_11 : ~halts (TM_from_str "1RB1LF_0LC1RB_1LG1RD_1RE---_1LA0RB_1LG0LE_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LB_1RG1LD_1LE---_1RA0LB_1RG0RE_1RD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_12 : ~halts (TM_from_str "1RB1LF_0LC1RC_0RD1LA_1RE1LD_1LF0RF_1RG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LC_0LD1RA_1LE1RD_1RF0LF_1LG0RD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_13 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA0RC_1LE0LG_1LF1LE_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RA0LC_1RE0RG_1RF1RE_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_14 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_---0RE_1LB0RC_0LA0LG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RA1RC_---0LE_1RB0LC_0RA0RG_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_15 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0RG0RE_1RF0RC_1RC0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RA1RC_0LG0LE_1LF0LC_1LC0RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_16 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_1RE1RD_0RA1RF_0RG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RA1RC_1LE1LD_0LA1LF_0LG0RA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_17 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LE1RD_0RC1RD_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RE1LD_0LC1LD_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_18 : ~halts (TM_from_str "1RB1LF_0LC1RD_1RA1LB_1RE0LD_1LA0RE_0LG0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1LA1RB_1LE0RD_1RA0LE_0RG0RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1181_19 : ~halts (TM_from_str "1RB1LF_0LC1RE_0RF1LD_1RB0LD_0RF0RE_1LG0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_0LF1RD_1LB0RD_0LF0LE_1RG0LB_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_20 : ~halts (TM_from_str "1RB1LF_0LC1RE_0RG0RD_1LA0LB_1RD1RC_1LD0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_0LG0LD_1RA0RB_1LD1LC_1RD0RA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_21 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA1RD_1LB1RF_0LG0RB_1RG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_1RA1LD_1RB1LF_0RG0LB_1LG0RA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1181_22 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD1LC_0RD0LE_1LA0RG_---0RB_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_1RD1RC_0LD0RE_1RA0LG_---0LB_1RB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_23 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD1LC_1LA0RA_0RG1RD_1RB0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_1RD1RC_1RA0LA_0LG1LD_1LB0RA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1181_24 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD1LC_1RB0LA_0RD1RE_---1LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_1RD1RC_1LB0RA_0LD1LE_---1RG_0RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
