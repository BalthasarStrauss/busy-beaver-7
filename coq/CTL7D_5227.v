(* CTL7D_5227.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5227) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1RE0LE_1LB1LF_0RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1LE0RE_1RB1RF_0LD1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_1LA1LE_1LB0LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_1RA1RE_1RB0RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_02 : ~halts (TM_from_str "1RB1RF_1LC0RF_---0LD_1RE0LG_1LA1LF_1RA0LE_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_---0RD_1LE0RG_1RA1RF_1LA0RE_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_03 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA1LD_1LE1LE_0LC0LE_---0RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0LA1RD_1RE1RE_0RC0RE_---0LG_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RA0LD_1RE1RD_1LF1LB_1RA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LA0RD_1LE1LD_1RF1RB_1LA0RE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD1LB_0RE1LE_0RA0LC_---0RG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD1RB_0LE1RE_0LA0RC_---0LG_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5227_06 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LD0LB_1RE0RC_0LA1RD_1RG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0RD0RB_1LE0LC_0RA1LD_1LG---_1LA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_07 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RA1LD_0LE0LB_0RC0LB_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1LA1RD_0RE0RB_0LC0RB_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_08 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LE0LD_1LC0LC_0RA0LA_0RG---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RE0RD_1RC0RC_0LA0RA_0LG---_1LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_09 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0LE_1LE1LC_1RF0RB_0RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB0RE_1RE1RC_1LF0LB_0LA1LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_10 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RA_1LE0LB_1RC1LB_0LC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LA_1RE0RB_1LC1RB_0RC0LG_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5227_11 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LD0LE_1LE1RD_1RF1LC_1RG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RD0RE_1RE1LD_1LF1RC_1LG0LA_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_12 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD0LC_1LE1LF_0LB1LB_1RA0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_0LD0RC_1RE1RF_0RB1RB_1LA0LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5227_13 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD1LC_1LF1LE_1LF1LB_1RG0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD1RC_1RF1RE_1RF1RB_1LG0LC_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5227_14 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0LE_1LE1RD_1RF1LC_1RG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0RE_1RE1LD_1LF1RC_1LG0LA_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_15 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD0LB_0RE0RA_1LC0RF_1RE1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD0RB_0LE0LA_1RC0LF_1LE1LF_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_16 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD0RF_1LE---_0LF1LE_1LG0LB_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_0RD0LF_1RE---_0RF1RE_1RG0RB_1LF1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_17 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RD_1RE---_1LA1LF_0LG0LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD0LD_1LE---_1RA1RF_0RG0RE_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5227_18 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD0LB_0RE1RA_1RF0RB_0LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1LD0RB_0LE1LA_1LF0LB_0RA0RF_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_19 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RE_0LE0RC_0LF0LD_1RA0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0LE_0RE0LC_0RF0RD_1LA0RF_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_20 : ~halts (TM_from_str "1RB1RG_1LB1LC_1LD1LC_1LE0LB_1RF0LF_0RA0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_1RD1RC_1RE0RB_1LF0RF_0LA0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_21 : ~halts (TM_from_str "1RB1RG_1LB1RC_1LD1LC_1LE0LC_1RF0LF_0RA0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1LC_1RD1RC_1RE0RC_1LF0RF_0LA0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_22 : ~halts (TM_from_str "1RB1RG_1LC0LE_---0RD_1LE1LD_0LF0LD_1LG1LB_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_---0LD_1RE1RD_0RF0RD_1RG1RB_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5227_23 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RA0LD_1RE0LD_0LF---_0RC1LB_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LA0RD_1LE0RD_0RF---_0LC1RB_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5227_24 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LE0LD_0LC1LD_1RF1RE_1RA1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RE0RD_0RC1RD_1LF1LE_1LA1RB_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
