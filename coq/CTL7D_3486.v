(* CTL7D_3486.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3486) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_00 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD1LC_1RE1RA_1LF1RG_1LD0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD1RC_1LE1LA_1RF1LG_1RD0RF_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_01 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LC0RD_---1RE_1LF0RB_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RC0LD_---1LE_1RF0LB_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_02 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD1RE_0LA1LD_0RG1LF_0LB0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD1LE_0RA1RD_0LG1RF_0RB0LD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_03 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1LE_1LE0RE_1LC1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD1RE_1RE0LE_1RC1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_04 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LD1LB_1LA1RF_0RF0RD_1LC0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_1RD1RB_1RA1LF_0LF0LD_1RC0RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3486_05 : ~halts (TM_from_str "1RB1LG_0LC1LF_0LA1RD_1RE0LE_1LB1RC_1LC0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RF_0RA1LD_1LE0RE_1RB1LC_1RC0RD_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3486_06 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RF_1LE0LE_1LF0LF_0LA1LB_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LF_1RE0RE_1RF0RF_0RA1RB_1RD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_07 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD1RA_1LE1RD_0LF0LA_1RD---_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD1LA_1RE1LD_0RF0RA_1LD---_0LE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_08 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD0LE_1RE1RA_1LF1RC_---1LA_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD0RE_1LE1LA_1RF1LC_---1RA_0RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_09 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD1RF_1LE0LE_1LB0LF_1RB1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1RD1LF_1RE0RE_1RB0RF_1LB1LC_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_10 : ~halts (TM_from_str "1RB1LG_0RC1LC_0RD1LF_1LE0LA_1LA0LC_0RD0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_0LD1RF_1RE0RA_1RA0RC_0LD0RE_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3486_11 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD0RA_0LE0RC_0RF---_1LF0LA_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD0LA_0RE0LC_0LF---_1RF0RA_0RF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_12 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RA_0LE0LC_1LF1LD_1LA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LA_0RE0RC_1RF1RD_1RA0RD_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_13 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LD0LC_1RE1LA_---0RF_1LD1RF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1RC_1RD0RC_1LE1RA_---0LF_1RD1LF_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_14 : ~halts (TM_from_str "1RB1LG_1LC0LB_0RD1LA_1LA1RE_0RF1RB_0RG---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_0LD1RA_1RA1LE_0LF1LB_0LG---_1LD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_15 : ~halts (TM_from_str "1RB1LG_1RC---_0LC0RD_1LE1RA_1LF0LF_0LG0LE_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0RC0LD_1RE1LA_1RF0RF_0RG0RE_1LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_16 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD1RA_0RE---_1LE0LF_1RB0LB_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD1LA_0LE---_1RE0RF_1LB0RB_1LC1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_17 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD1RD_0RF0LE_1LA1LC_0RB1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD1LD_0LF0RE_1RA1RC_0LB1LF_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_18 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RC_0LF1LE_0RA0LA_0RB0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LC_0RF1RE_0LA0RA_0LB0RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_19 : ~halts (TM_from_str "1RB1RA_0LC1LC_---1LD_1LE0LF_1RF0RD_0RA1LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RC_---1RD_1RE0RF_1LF0LD_0LA1RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_20 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0LA_1RE0LF_1LF0LE_0RA0LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_0LD0RA_1LE0RF_1RF0RE_0LA0RG_0RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_21 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RF_1LE1LD_1RA0LE_1RG0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LF_1RE1RD_1LA0RE_1LG0LE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3486_22 : ~halts (TM_from_str "1RB1RA_0RC1LF_1RD1RG_1LE1LA_0LB1LE_0LC0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1LD1LG_1RE1RA_0RB1RE_0RC0RF_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3486_23 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RD0LC_0RE1LB_0RD1RA_1LG1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1LD0RC_0LE1RB_0LD1LA_1RG1RF_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3486_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RD0LC_1LE1LA_---1LF_0LG0LE_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1LD0RC_1RE1RA_---1RF_0RG0RE_1RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
