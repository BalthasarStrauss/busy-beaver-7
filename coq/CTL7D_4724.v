(* CTL7D_4724.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4724) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4724_00 : ~halts (TM_from_str "1RB1RC_1LC---_1RF1LD_1LE0LC_1RC1LG_0RA0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LF1RD_1RE0RC_1LC1RG_0LA0RG_1RC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4724_01 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1LD_1RE0LC_0LC1LF_1LC1LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG1RD_1LE0RC_0RC1RF_1RC1RE_0LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4724_02 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1LD_1RE0RF_0LC1LF_1LC1LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG1RD_1LE0LF_0RC1RF_1RC1RE_0LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_03 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_0RC1LE_1LF0LD_1LG0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_0LC1RE_1RF0RD_1RG0LC_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_04 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_0RE0LB_1LA1RA_1RE1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0LA_0LE0RB_1RA1LA_1LE1LG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_05 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD1RA_0RB1LE_1RB0LD_0RG1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD1LA_0LB1RE_1LB0RD_0LG1LA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_06 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LB1LD_1RE1RF_---1RA_1LG0RF_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_1RB1RD_1LE1LF_---1LA_1RG0LF_1RB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4724_07 : ~halts (TM_from_str "1RB1RD_1LC---_1LG0RA_0RE0LE_0RF1LC_1RC1RF_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RG0LA_0LE0RE_0LF1RC_1LC1LF_1RF1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_08 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1LC_1RF0LE_1RE0LC_0RG0RF_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LA1RC_1LF0RE_1LE0RC_0LG0LF_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_09 : ~halts (TM_from_str "1RB1RE_0RC0LD_0LD---_1LE0RG_1LF1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_0RD---_1RE0LG_1RF1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_10 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RA1RF_0RC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LA1LF_0LC0LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_11 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RA1RF_0RC1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LA1LF_0LC1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_12 : ~halts (TM_from_str "1RB1RE_1LC0RG_---1LD_1RA1LB_1RA0LF_0RE1LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_---1RD_1LA1RB_1LA0RF_0LE1RF_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_13 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD0LC_0RD0RB_1RF1RG_0RA---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD0RC_0LD0LB_1LF1LG_0LA---_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_14 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RD0LC_1RA0RG_1LF---_0LG1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0LD0RC_1LA0LG_1RF---_0RG1RG_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_15 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD1RA_1LA0LE_1RF0LD_0RC0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD1LA_1RA0RE_1LF0RD_0LC0LG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_16 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD1RA_1LA0LE_1RF0LD_0RC1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD1LA_1RA0RE_1LF0RD_0LC1LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4724_17 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0LB_0LE---_1LF0LE_1RA1RC_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0RD0RB_0RE---_1RF0RE_1LA1LC_1RE0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_18 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0LC0RD_0RF1LC_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_0RC0LD_0LF1RC_1LA1LG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_19 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_20 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RB1LD_1LC1LE_1LF0LC_1RG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0LB1RD_1RC1RE_1RF0RC_1LG0LA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_21 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RA_1LE0LB_1RC1LB_0LC1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LA_1RE0RB_1LC1RB_0RC1LG_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_22 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_1RE1LC_1LA---_1RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RD_1LE1RC_1RA---_1LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_23 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RE_0RB0LE_1LC0LE_0RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0LE_0LB0RE_1RC0RE_0LD1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4724_24 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LF0LD_0RE1LC_1LD1RE_1RA0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RF0RD_0LE1RC_1RD1LE_1LA0LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
