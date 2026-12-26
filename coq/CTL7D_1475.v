(* CTL7D_1475.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1475) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_00 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RB1LD_---0LE_1RF0LC_0RA1LG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_0LB1RD_---0RE_1LF0RC_0LA1RG_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_01 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RB1LD_---0LE_1RF0LC_0RA1RG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_0LB1RD_---0RE_1LF0RC_0LA1LG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_02 : ~halts (TM_from_str "1RB1RC_1LA1LG_0RB1LD_---0RE_0LF1LE_1RC0LC_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RG_0LB1RD_---0LE_0RF1RE_1LC0RC_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_03 : ~halts (TM_from_str "1RB1RC_1LA1LG_0RB1LD_---0RE_0LF1LE_1RC0LC_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RG_0LB1RD_---0LE_0RF1RE_1LC0RC_0LD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_04 : ~halts (TM_from_str "1RB1RC_1LA1LG_0RB1LD_---0RE_0LF1LE_1RG0LC_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RG_0LB1RD_---0LE_0RF1RE_1LG0RC_0LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_05 : ~halts (TM_from_str "1RB1RC_1LA1LG_0RF1LD_---0LE_1RC0LC_1LA1RC_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RG_0LF1RD_---0RE_1LC0RC_1RA1LC_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_06 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RF1LD_---0LE_1RC0LC_1LB0LG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RG_1LF1RD_---0RE_1LC0RC_1RB0RG_1LC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_07 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RG1LD_---0RE_0LF1LE_1RA0LC_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RG_1LG1RD_---0LE_0RF1RE_1LA0RC_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_08 : ~halts (TM_from_str "1RB1RC_1LA1RD_---0RB_1LE1RA_1RG0LF_1RE0LE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LD_---0LB_1RE1LA_1LG0RF_1LE0RE_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_09 : ~halts (TM_from_str "1RB1RC_1LA1RE_0LD1LC_0RE0LG_1RB0RF_1RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_0RD1RC_0LE0RG_1LB0LF_1LA0RD_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1475_10 : ~halts (TM_from_str "1RB1RC_1LA1RE_0LG0LD_1LA1LD_---0RF_1LC0RG_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_0RG0RD_1RA1RD_---0LF_1RC0LG_1LF1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_11 : ~halts (TM_from_str "1RB1RC_1LA1RE_1RF1LD_1LA0LD_0RF---_1RG1RF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_1LF1RD_1RA0RD_0LF---_1LG1LF_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1475_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LF1LD_0RE1RD_0RB0LA_1LE0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RF1RD_0LE1LD_0LB0RA_1RE0LG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1475_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LF1RD_0RE1LA_0RB0LA_1LE0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RF1LD_0LE1RA_0LB0RA_1RE0LG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RB0LD_1RB1LE_1LC0LE_0RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LB0RD_1LB1RE_1RC0RE_0LA0LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LA1RD_1LE1LG_0LC0LE_1RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RA1LD_1RE1RG_0RC0RE_1LG---_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_16 : ~halts (TM_from_str "1RB1RC_1LA1RG_---1LD_0LE1LE_1RF0LD_1RA1LF_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_---1RD_0RE1RE_1LF0RD_1LA1RF_1LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1475_17 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LD0RD_1LE1RA_1LF0RB_0RC0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RD0LD_1RE1LA_1RF0LB_0LC0RF_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1475_18 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LD0RD_1LE1RA_1LF0RF_0RC0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RD0LD_1RE1LA_1RF0LF_0LC0RF_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_19 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE0RD_1LC1LG_0RF0LD_1RC1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RE0LD_1RC1RG_0LF0RD_1LC1LB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_20 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0RD_0LE1LD_1LF1LC_1LA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LA0LD_0RE1RD_1RF1RC_1RA0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_21 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RE1LD_0LC0LD_1LF---_0RA1RF_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LE1RD_0RC0RD_1RF---_0LA1LF_1RB0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_22 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RF0LD_1LC1LE_1RA0RC_1RD0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1LF0RD_1RC1RE_1LA0LC_1LD0LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_23 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LC1LD_1RE0LD_1RB0LF_---1LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RC1RD_1LE0RD_1LB0RF_---1RG_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1475_24 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1LE_---1LE_1LF0LG_1LG1RF_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD1RE_---1RE_1RF0RG_1RG1LF_1RA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
