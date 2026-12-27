(* CTL7D_3305.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3305) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_00 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RD1LD_0RE0LA_1RF1RD_1RA---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1LD1RD_0LE0RA_1LF1LD_1LA---_0RD0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_01 : ~halts (TM_from_str "1RB0LG_0LC0RG_1RE1LD_1RE0LC_0LE1RF_1LC0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LG_1LE1RD_1LE0RC_0RE1LF_1RC0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_02 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RF0LD_0RE1LF_1LB0RA_0LE1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LF0RD_0LE1RF_1RB0LA_0RE1LE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_03 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RF_0RE0RG_1LF1RG_1LA1RE_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LF_0LE0LG_1RF1LG_1RA1LE_1LD0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_04 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD1RE_1LB0RG_1RF1LB_1LA1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD1LE_1RB0LG_1LF1RB_1RA1LC_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_05 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD1RE_1LB1LD_1RF1LB_1LA1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD1LE_1RB1RD_1LF1RB_1RA1LC_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_06 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RC_1LE1LG_1LF0LD_0LG---_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LC_1RE1RG_1RF0RD_0RG---_1RA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_07 : ~halts (TM_from_str "1RB0LG_0RC0RE_0LD0RF_0RE1LA_1LF---_0LA1RA_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0RD0LF_0LE1RA_1RF---_0RA1LA_1LG1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3305_08 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD0RG_1LE---_1LA0LC_1RE0RA_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0RD0LG_1RE---_1RA0RC_1LE0LA_0LC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_09 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD0RA_0LE0LD_---1LF_0LA0LC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1RD0LA_0RE0RD_---1RF_0RA0RC_1LD1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_10 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD1RF_1LE0LE_1LB0LF_1RB1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD1LF_1RE0RE_1RB0RF_1LB1LC_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_11 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA0RB_0RE0LE_0LF1RA_1LA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RA0LB_0LE0RE_0RF1LA_1RA1RF_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_12 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD---_1RC1LB_1LD0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_0RD---_1LC1RB_1RD0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_13 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD1LA_1RB1LB_0RF0RD_1LG---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1RD1RA_1LB1RB_0LF0LD_1RG---_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_14 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD0LA_0RE---_1LF1RC_1RB0LC_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD0RA_0LE---_1RF1LC_1LB0RC_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3305_15 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD1RB_0RE1LF_1LC1RA_---1LA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD1LB_0LE1RF_1RC1LA_---1RA_1RA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_16 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1LD_1LE1LF_1LC0LE_1LA0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD1RD_1RE1RF_1RC0RE_1RA0LB_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_17 : ~halts (TM_from_str "1RB0LG_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1LD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_18 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RD1LD_0RB1LE_0LF0RF_1RA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0LD1RD_0LB1RE_0RF0LF_1LA0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_19 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LE1LD_1LB1LC_1RA0LA_1LC0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RE1RD_1RB1RC_1LA0RA_1RC0LE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_20 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0RD_---1RE_1RF0RC_1LG1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LA0LD_---1LE_1LF0LC_1RG1RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_21 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LB1LD_1RE0LA_0RG0RF_---1RE_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RB1RD_1LE0RA_0LG0LF_---1LE_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3305_22 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RE0LD_1RE0LE_1RB1LF_1RA1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LE0RD_1LE0RE_1LB1RF_1LA1RE_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_23 : ~halts (TM_from_str "1RB0LG_1LC0RD_---0RB_0RE1LA_1LF1LA_1LG1LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---0LB_0LE1RA_1RF1RA_1RG1RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3305_24 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_1LA1LD_0RB1LA_0RC---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1RD_1RA1RD_0LB1RA_0LC---_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
