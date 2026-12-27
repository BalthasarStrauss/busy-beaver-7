(* CTL7D_4447.v — 18 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4447) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0LF_1LA1LD_0RC---_1LF0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD0RF_1RA1RD_0LC---_1RF0RG_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LE_0RE0RB_1LF1LC_0LC1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0RE_0LE0LB_1RF1RC_0RC1LA_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_02 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RD_1RG0LA_0LF1LE_1RA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LD_1LG0RA_0RF1RE_1LA1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_03 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RD_1RG0LA_0LF1LA_1RB1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LD_1LG0RA_0RF1RA_1LB1RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_04 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD0LE_0LE0LA_0RA1LC_0LA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD0RE_0RE0RA_0LA1RC_0RA1RG_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4447_05 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD1RC_1RE0RG_1LF---_1LB1LA_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD1LC_1LE0LG_1RF---_1RB1RA_1LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4447_06 : ~halts (TM_from_str "1RB1LG_0LC1RA_0RC1RD_1RE---_0RF0RG_1LG0RC_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LA_0LC1LD_1LE---_0LF0LG_1RG0LC_1RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_07 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0LE_0LE1LA_0RF1LC_1LE1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0RE_0RE1RA_0LF1RC_1RE1LB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4447_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_---1LD_0LE1LD_0RA0LD_1RF1RA_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---1RD_0RE1RD_0LA0RD_1LF1LA_0RB0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LA_1RE0LF_1LD1RF_0RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0RA_1LE0RF_1RD1LF_0LA0RD_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_10 : ~halts (TM_from_str "1RB1RB_1LC1RG_1RD0LD_1LB0LE_---0LF_1LA0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_1LD0RD_1RB0RE_---0RF_1RA0LG_0LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_11 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RD0RA_1RE0RG_1LB1LE_0LE1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LD0LA_1LE0LG_1RB1RE_0RE1RD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_12 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LD1RA_0RC0LE_1LF0RE_0LD0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RD1LA_0LC0RE_1RF0LE_0RD0LB_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_13 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LA1LD_1LE0LC_1RF0RB_---1RA_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RA1RD_1RE0RC_1LF0LB_---1LA_1LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA1LD_1LE1LC_0RB0LD_0RG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RA1RD_1RE1RC_0LB0RD_0LG1LB_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_15 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RA_1RE1LD_1LF0LA_0RE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0RD0LA_1LE1RD_1RF0RA_0LE0RG_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_16 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB1LB_1RG---_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1LD0LA_1RB1RE_0RB1RB_1LG---_0RE1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4447_17 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0LF_0LE1LB_0LG1RB_1LC---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0RF_0RE1RB_0RG1LB_1RC---_1LG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
