(* CTL7D_6516.v — 19 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6516) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6516_00 : ~halts (TM_from_str "1RB1LG_1RC1RF_0RD1LB_1LE1RE_1RC1LF_1LA0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_0LD1RB_1RE1LE_1LC1RF_1RA0RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6516_01 : ~halts (TM_from_str "1RB1RA_0RC1RG_0RD1RD_0RE1LD_1RF0LF_1LE1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_0LD1LD_0LE1RD_1LF0RF_1RE1RB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6516_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LD1LC_1LA1LG_1RF1RB_0RA1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RD1RC_1RA1RG_1LF1LB_0LA1RB_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6516_03 : ~halts (TM_from_str "1RB1RB_0LC1RE_1LD1LB_1LA0LB_0RB0RF_0RG---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1LE_1RD1RB_1RA0RB_0LB0LF_0LG---_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6516_04 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RG_0LF1LE_0RG1RD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LG_0RF1RE_0LG1LD_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6516_05 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG0LD_0RB1LB_0LD0RF_1RA---_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LG0RD_0LB1RB_0RD0LF_1LA---_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6516_06 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RF_0LE0RG_1RB0LC_1LG0RA_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LF_0RE0LG_1LB0RC_1RG0LA_0LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6516_07 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RD_0LE0RC_1RA0LD_1RG---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD1LD_0RE0LC_1LA0RD_1LG---_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6516_08 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA1LD_1LB1RE_0RG1RF_---0LB_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0LA1RD_1RB1LE_0LG1LF_---0RB_0RC0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6516_09 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA1LD_1LB1RE_0RG1RF_---0LB_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0LA1RD_1RB1LE_0LG1LF_---0RB_1LB0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6516_10 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RD0RA_1LE0LE_1LG1LF_1LA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0LD0LA_1RE0RE_1RG1RF_1RA1RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6516_11 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RG_0RF0LE_0LG1LF_0LE0RD_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD0LG_0LF0RE_0RG1RF_0RE0LD_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6516_12 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_0RA---_1RF1LG_1RB1LA_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RA0RC_0LA---_1LF1RG_1LB1RA_0LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6516_13 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LC1LA_0RG0LC_1RF1LE_---0LC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RC1RA_0LG0RC_1LF1RE_---0RC_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6516_14 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LB1LD_0RB0RA_1RF---_0RG0RB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RB1RD_0LB0LA_1LF---_0LG0LB_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6516_15 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD---_0LE1LD_1RF0LG_0RA0RF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD---_0RE1RD_1LF0RG_0LA0LF_1RA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6516_16 : ~halts (TM_from_str "1RB1RF_0LC1LE_1LD1LC_0RE0LC_1RF1RE_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_1RD1RC_0LE0RC_1LF1LE_0LG0LA_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6516_17 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RF1LD_0LE---_1RF0LB_1RG0LG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_0LF1RD_0RE---_1LF0RB_1LG0RG_0LA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6516_18 : ~halts (TM_from_str "1RB1RG_1RC1LF_0LD0LE_0RA1LC_0LD0RA_1LE1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_0RD0RE_0LA1RC_0RD0LA_1RE1LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
