(* CTL7D_259.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 259) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB0LG_1RE1RA_0RF1LF_1LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0RB0RG_1LE1LA_0LF1RF_1RA0RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB1LC_1RE0LF_0RF1RG_0RC0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0RB1RC_1LE0RF_0LF1LG_0LC0RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD1LF_0RE---_0RF0RG_0LG1RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0RD1RF_0LE---_0LF0LG_0RG1LA_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB0LA_1RF1RE_0RC0RA_1LC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB0RA_1LF1LE_0LC0LA_1RC0LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_259_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RD1LD_1LE1RF_1RC0LD_0RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0LD1RD_1RE1LF_1LC0RD_0LG1LB_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_259_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RD1LD_1LE1RF_1RF0LD_0RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0LD1RD_1RE1LF_1LF0RD_0LG1LB_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_259_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LE_1RA0RF_0LG1LF_0RD1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RE_1LA0LF_0RG1RF_0LD1LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RF_0LB1RD_0RG1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LF_0RB1LD_0LG1LE_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0LD1RE_0RF---_1RG1RB_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_0RD1LE_0LF---_1LG1LB_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0RE1RG_1RF1RB_1RB1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_0LE1LG_1LF1LB_1LB1LF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LG_1LA0LD_1RF1RA_0RD1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RG_1RA0RD_1LF1LA_0LD1RD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_0LB0LG_1RE0RF_0LA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RC_0RB0RG_1LE0LF_0RA1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_0LB1LE_0LF0RG_---0RB_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RC_0RB1RE_0RF0LG_---0LB_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_0LB1LE_1LF0RG_---1RB_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RC_0RB1RE_1RF0LG_---1LB_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_0LB1LG_1RE0RF_0LA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RC_0RB1RG_1LE0LF_0RA1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_15 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_0LB1LG_1RE0RF_0LA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RC_0RB1RG_1LE0LF_0RA1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_16 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_1RA1RD_1LF0RF_1RG1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RC_1LA1LD_1RF0LF_1LG1RE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_17 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB---_0RF0LF_0RG0RA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB---_0LF0RF_0LG0LA_0RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_18 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB0LF_0RF0LF_1RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB0RF_0LF0RF_1LG0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_19 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LD_0LB0LC_1RF---_0RG0RC_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RD_0RB0RC_1LF---_0LG0LC_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_20 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1LE1LD_1LA1LF_0RA1RG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1RE1RD_1RA1RF_0LA1LG_0LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_21 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1LE1LD_1LA1LF_0RA1RG_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1RE1RD_1RA1RF_0LA1LG_0LF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_22 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1LE1LD_1LA1LF_0RA1RG_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1RE1RD_1RA1RF_0LA1LG_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_23 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1LE1LD_1LA1LF_0RA1RG_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1RE1RD_1RA1RF_0LA1LG_1RF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_259_24 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LC_1LA0RA_1RF1RF_0RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RC_1RA0LA_1LF1LF_0LD1LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
