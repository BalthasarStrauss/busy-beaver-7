(* CTL7D_1925.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1925) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_00 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD0LC_1RE0LC_1RA1LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD0RC_1LE0RC_1LA1RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_01 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1LF_1RE---_0RF0RD_1LG1RB_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1RF_1LE---_0LF0LD_1RG1LB_0RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_02 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1RE0RB_1LF0LA_0LB0RG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD---_1LE0LB_1RF0RA_0RB0LG_1LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_03 : ~halts (TM_from_str "1RB0LB_1RC0RA_0RD---_1LE1RG_1LF0LF_1RG0LE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_0LD---_1RE1LG_1RF0RF_1LG0RE_0LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_04 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD0LF_1RE0RD_0LA0RB_0LG1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD0RF_1LE0LD_0RA0LB_0RG1RF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_05 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD1LC_1LE0LA_1RF1LG_0LC0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RD1RC_1RE0RA_1LF1RG_0RC0LE_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_06 : ~halts (TM_from_str "1RB0LB_1RC1RA_1LD0RF_1LF0LE_---0LC_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LA_1RD0LF_1RF0RE_---0RC_1LB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_07 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RA0LE_0RC0LD_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LA0RE_0LC0RD_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_08 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD0LA_1RE1LG_0RF0RG_1LG1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_0LD0RA_1LE1RG_0LF0LG_1RG1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_09 : ~halts (TM_from_str "1RB0LB_1RC1RG_1RD1RG_0RE1LD_1RF0LF_1LA---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1LD1LG_0LE1RD_1LF0RF_1RA---_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1925_10 : ~halts (TM_from_str "1RB0LC_0LC0LA_1LF0LD_1RE1LB_1RF---_1RG1RE_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RA_1RF0RD_1LE1RB_1LF---_1LG1LE_0RD0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_11 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LD0LD_1LA1RA_0RF1RG_1LC---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_1RD0RD_1RA1LA_0LF1LG_1RC---_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_12 : ~halts (TM_from_str "1RB0LC_0LC1RE_---0LD_1LA1LD_1RF0LE_1RG1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_---0RD_1RA1RD_1LF0RE_1LG1RF_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1925_13 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LG1LD_0LE0RA_1RF---_0RB1RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LG_1RG1RD_0RE0LA_1LF---_0LB1LG_1LF0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1925_14 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LF_1RE0RF_1LC0RD_1RG0LA_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD1RF_1LE0LF_1RC0LD_1LG0RA_1LB1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_15 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RE_1LA0LD_0RG1RF_1RB---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1LE_1RA0RD_0LG1LF_1LB---_1LA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_16 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA1LC_0RE1RA_0LG---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA1RC_0LE1LA_0RG---_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1925_17 : ~halts (TM_from_str "1RB0LC_0RC1RA_1RD1LC_1LA1RE_1RF0RA_---0RG_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1LD1RC_1RA1LE_1LF0LA_---0LG_0LC0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_18 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1LG_0LE1RA_---0LF_1LB1LF_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1RG_0RE1LA_---0RF_1RB1RF_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_19 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LG_0RD0LE_1LA0RA_1RE1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RG_0LD0RE_1RA0LA_1LE1LF_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_20 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LG_0LE0LD_1RF1RB_1RE0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RG_0RE0RD_1LF1LB_1LE0LE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_21 : ~halts (TM_from_str "1RB0LC_1LA1LF_0RD0LA_1LE---_1LA---_1RC1RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_0LD0RA_1RE---_1RA---_1LC1LG_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_22 : ~halts (TM_from_str "1RB0LC_1LA1RA_0LD0LE_1LE---_1RF0LG_0RF0RB_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_0RD0RE_1RE---_1LF0RG_0LF0LB_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_23 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RF_---1LF_0RG1RB_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LF_---1RF_0LG1LB_0RB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1925_24 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LF_1RF1RE_1RA0RC_0RE0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB1RF_1LF1LE_1LA0LC_0LE0LG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
