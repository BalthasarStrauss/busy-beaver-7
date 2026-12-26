(* CTL7D_1162.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1162) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_00 : ~halts (TM_from_str "1RB0RF_1RC---_0LD0RF_1RE1LD_1RA0LE_1LC1RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0RD0LF_1LE1RD_1LA0RE_1RC1LG_0LA0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_1LE0LD_0LF1LE_1RG0LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LE_1RE0RD_0RF1RE_1LG0RF_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0LE_0LE1RA_1LC1LE_0RE0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0LD0RE_0RE1LA_1RC1RE_0LE0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_03 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LA_1RE1RF_1LB0LB_1RA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RA_1LE1LF_1RB0RB_1LA1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_04 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD1RA_0LE0RB_1LF1LE_1RD0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_0LD1LA_0RE0LB_1RF1RE_1LD0RF_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_05 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LD_1LA1LE_1LG1LC_1LF1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RD_1RA1RE_1RG1RC_1RF1LE_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_06 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LA_1LE0LD_0LF1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1RA_1RE0RD_0RF1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_07 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LE_---0LC_1LF0LG_1RC0LE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1RE_---0RC_1RF0RG_1LC0RE_1RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_08 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RA_1LE0LD_0LF1LE_0RG0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LA_1RE0RD_0RF1RE_0LG0RF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_09 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0RG_1LD1LE_0LF0LE_1RF0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD0LG_1RD1RE_0RF0RE_1LF0RB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_10 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LD---_1LE1LD_0LF0RG_0RG1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_0RD---_1RE1RD_0RF0LG_0LG1LG_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_11 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD---_0RB1RE_1LF0LG_1RA1LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD---_0LB1LE_1RF0RG_1LA1RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_12 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD0LC_0RE1LD_1RE1LF_0LA1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0RD0RC_0LE1RD_1LE1RF_0RA1LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_13 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1RF_0LE1LD_0LA1RA_1LE0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1LF_0RE1RD_0RA1LA_1RE0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_14 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RF_1LE0LD_1LF0LE_1RA1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LF_1RE0RD_1RF0RE_1LA1RF_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_15 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD0RF_1LE1LG_---1RB_1RA0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD0LF_1RE1RG_---1LB_1LA0RG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1162_16 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0LC_1LE0LC_1RE0LA_1RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0RC_1RE0RC_1LE0RA_1LG---_1LA0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_17 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LC_1LA0LE_1LG1LC_1RA0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RC_1RA0RE_1RG1RC_1LA0LD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1162_18 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LG_0RB1LE_---0LC_1RB0LF_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RG_0LB1RE_---0RC_1LB0RF_1RA1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_19 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RA_1LE0LD_1RA1LG_1RA---_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1LA_1RE0RD_1LA1RG_1LA---_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_20 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD1LB_1LA1LC_1RG1RA_1LF0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_0RD1RB_1RA1RC_1LG1LA_1RF0LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_21 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1LA_1LE0LD_0LF1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD1RA_1RE0RD_0RF1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_22 : ~halts (TM_from_str "1RB0RF_1RC1RF_0LD1RG_1LE1LD_1RA0LE_0LF0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_0RD1LG_1RE1RD_1LA0RE_0RF0LE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_23 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RF0LD_1RE1LC_1LE1LB_1RA0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_0LF0RD_1LE1RC_1RE1RB_1LA0LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1162_24 : ~halts (TM_from_str "1RB0RG_0LC1LA_---1LD_1LE1LD_0RF0LB_1LG1RF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_---1RD_1RE1RD_0LF0RB_1RG1LF_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
