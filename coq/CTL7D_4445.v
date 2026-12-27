(* CTL7D_4445.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4445) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_00 : ~halts (TM_from_str "1RB---_0RC1LC_1LA0RD_1LB0RE_1LF1LG_0LF1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RA0LD_1RB0LE_1RF1RG_0RF1LE_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4445_01 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_1RE0LD_1RB1RC_0RF1RG_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LA1RD_1LE0RD_1LB1LC_0LF1LG_1LG0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_02 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_0LG0RB_0RG1LF_1RB0LF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_0RG0LB_0LG1RF_1LB0RF_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_03 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LC_1LE0RB_1RD0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0RC_1RE0LB_1LD0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_04 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LC_1LE0RB_1RE0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0RC_1RE0LB_1LE0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_05 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0RC_1LE0RB_1RF0LG_1LA0LF_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0LC_1RE0LB_1LF0RG_1RA0RF_0RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_1LA0LE_1LG1LA_0RF1RC_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RE_1RA0RE_1RG1RA_0LF1LC_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4445_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LD_0LE1LD_1RA0LC_0RG0RE_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RD_0RE1RD_1LA0RC_0LG0LE_1LB1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_08 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0LD_1RE---_0LF1LA_1RG1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA0RD_1LE---_0RF1RA_1LG1LG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_09 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LA0LD_1RE---_0RE0RB_0LG1LA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RA0RD_1LE---_0LE0LB_0RG1RA_1LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_10 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LF0LD_1RE---_0RE0RB_1RF1LB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RF0RD_1LE---_0LE0LB_1LF1RB_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_11 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RG0LD_1RE---_0RE0RF_1LB0LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LG0RD_1LE---_0LE0LF_1RB0RG_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_12 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA0RD_1RF1LE_0LD---_0RF0RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA0LD_1LF1RE_0RD---_0LF0LB_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4445_13 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LD_1RE1LG_1LB0RF_0RF0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RD_1LE1RG_1RB0LF_0LF0LD_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_14 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LD1LC_0RE1LB_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_0RD1RC_0LE1RB_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_15 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RG1LD_0LE0RE_0RF1LB_1LA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_1LG1RD_0RE0LE_0LF1RB_1RA0LA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4445_16 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LA0LD_0RB0RD_1RF1LE_0RG0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RA0RD_0LB0LD_1LF1RE_0LG0RB_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_17 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD1LC_1LF0LE_1RG1RF_1RA0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1LD1RC_1RF0RE_1LG1LF_1LA0RA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_18 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_0LD1LE_0LC1RF_0RF1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_0RD1RE_0RC1LF_0LF1RG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_19 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0LE_1LA1LD_1LF---_1LF0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0RE_1RA1RD_1RF---_1RF0RG_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_20 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0RG_0LA1LF_1LE0LF_1LD---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0LG_0RA1RF_1RE0RF_1RD---_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4445_21 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD0LF_0LA0RD_1LA---_0RA0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD0RF_0RA0LD_1RA---_0LA0RG_1RF1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_22 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LA_1LE0RG_1LC---_1LE1LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RA_1RE0LG_1RC---_1RE1RF_1LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_23 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0LD_0LF1LE_1RC0LE_1RG---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA0RD_0RF1RE_1LC0RE_1LG---_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4445_24 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA1RC_1LB0RE_1RG0RD_0LA1LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA1LC_1RB0LE_1LG0LD_0RA1RF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
