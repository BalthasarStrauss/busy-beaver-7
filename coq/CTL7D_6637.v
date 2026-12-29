(* CTL7D_6637.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6637) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0RE_1LA0LA_1RB1RF_0RE1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1LD0LE_1RA0RA_1LB1LF_0LE1LG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0RE_1RE0LA_1RG---_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LA_1RA0LE_1LE0RA_1LG---_0LB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6637_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RC_1LA1RA_1LD0RC_---1LG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LC_1RA1LA_1RD0LC_---1RG_1RB0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LC_1RA1LG_1RF1RE_0RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RC_1LA1RG_1LF1LE_0LA0RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RA_1LE1RE_0LA1RF_1LB---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LA_1RE1LE_0RA1LF_1RB---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_05 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RG_0LA1RD_1LF1LE_1RG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_0RD0LG_0RA1LD_1RF1RE_1LG1RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_06 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RG_0RE0RA_1LF1RF_0LA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1LG_0LE0LA_1RF1LF_0RA0LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_07 : ~halts (TM_from_str "1RB0LF_0RC0LC_1RD0LA_1LB0RE_---1LB_1RB1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1LD0RA_1RB0LE_---1RB_1LB1RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_08 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RG_1LE1RF_0LA1LF_0LA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LG_1RE1LF_0RA1RF_0RA0LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6637_09 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1RE---_1LF1RF_0RG1LB_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_1LE---_1RF1LF_0LG1RB_1RE0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_1LA1RG_1LF0RB_0LB---_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE0RD_1RA1LG_1RF0LB_0RB---_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_11 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1LB_1LE0LE_1RF1LG_1RA0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1RB_1RE0RE_1LF1RG_1LA0LF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6637_12 : ~halts (TM_from_str "1RB0RA_1RC1LE_1LD1RE_---0RE_0RA1RF_1LG0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RE_1RD1LE_---0LE_0LA1LF_1RG0RG_0LC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_13 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD1LA_1LG0LE_1LC0LF_1LA1RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD1RA_1RG0RE_1RC0RF_1RA1LC_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_14 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RC1LD_1LB1RA_0RF0LD_---0RG_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LE_1LC1RD_1RB1LA_0LF0RD_---0LG_0RG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_15 : ~halts (TM_from_str "1RB0RD_0RC1LD_0LD1RD_1LE0RE_1LF1RA_1LB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RD_0RD1LD_1RE0LE_1RF1LA_1RB0RG_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_16 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RE1RA_0LC0RC_1LF0RG_1RA0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LE1LA_0RC0LC_1RF0LG_1LA0RB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_17 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LE0LD_1LE0LB_1RD1RG_1RE---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RE0RD_1RE0RB_1LD1LG_1LE---_0LB1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6637_18 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD1RE_1LF1LB_0RG0RC_---1LE_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD1LE_1RF1RB_0LG0LC_---1RE_1LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_19 : ~halts (TM_from_str "1RB0RF_0LC1RC_1LE0RD_1LA0RA_1RF0LB_---1RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1RE0LD_1RA0LA_1LF0RB_---1LG_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6637_20 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LC_0RA1RB_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0RD1RC_0LA1LB_1RF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_21 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LA_0LE1RA_0LB1LE_0RG0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RA_0RE1LA_0RB1RE_0LG0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_22 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1LC_0RE0LC_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1RC_0LE0RC_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1LE1RB_0RB0LG_1RB1RE_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1RE1LB_0LB0RG_1LB1LE_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6637_24 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1LC_0RE0LC_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1RC_0LE0RC_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
