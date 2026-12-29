(* CTL7D_6564.v — 17 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6564) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6564_00 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF1LD_1RA0RE_---0LF_1LG0RD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF1RD_1LA0LE_---0RF_1RG0LD_1RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6564_01 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LF0LD_1LE0RA_0LB0RB_1LG1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RF0RD_1RE0LA_0RB0LB_1RG1LD_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6564_02 : ~halts (TM_from_str "1RB1RD_0RC0RE_1LD1RD_0LE0RG_1RF0LD_1RB1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LE_1RD1LD_0RE0LG_1LF0RD_1LB1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6564_03 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1RD_0LE0RC_1RA0LD_1RG---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD1LD_0RE0LC_1LA0RD_1LG---_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6564_04 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LD1RD_0LE0RC_1RF0LD_1RB1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1RD1LD_0RE0LC_1LF0RD_1LB1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6564_05 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LB_1RE0RA_0LC1RF_1LA0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RB_1LE0LA_0RC1LF_1RA0LG_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6564_06 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0LD_1RE0RF_1LB0LB_1RG---_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0RD_1LE0LF_1RB0RB_1LG---_0LD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6564_07 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RB0LB_0RG0RA_1RF---_1RG0RC_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1LB0RB_0LG0LA_1LF---_1LG0LC_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6564_08 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_0LC0LB_1RA---_0RG0LC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_0LE1RD_0RC0RB_1LA---_0LG0RC_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6564_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_0RE1LA_1LF0RC_1RD1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_0LE1RA_1RF0LC_1LD1RG_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6564_10 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LD0LC_0RE0LG_---1RF_0RG0RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1RD0RC_0LE0RG_---1LF_0LG0LA_1RB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6564_11 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LA1LD_0RE1LF_1RA1RE_0LC0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0RA1RD_0LE1RF_1LA1LE_0RC0LD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6564_12 : ~halts (TM_from_str "1RB1RF_1RC0RF_1RD0LF_1LE0RG_1LC1LF_1RA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1LD0RF_1RE0LG_1RC1RF_1LA0RE_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6564_13 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LA0RD_0LE1LB_1LC0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1RA0LD_0RE1RB_1RC0LF_1LA---_0LE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6564_14 : ~halts (TM_from_str "1RB1RG_1LC0RB_1RF0LD_0LE0LC_1LF0RD_1LC1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1LF0RD_0RE0RC_1RF0LD_1RC1LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6564_15 : ~halts (TM_from_str "1RB1RG_1LC0RB_1RF0LD_0LE0LC_1LF1RG_1LC1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1LF0RD_0RE0RC_1RF1LG_1RC1LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6564_16 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1LF_1LA1LD_---0LC_1LB0LA_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1RF_1RA1RD_---0RC_1RB0RA_0LA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
