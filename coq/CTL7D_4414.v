(* CTL7D_4414.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4414) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_---1LE_1LG1LF_1LG0LC_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_---1RE_1RG1RF_1RG0RC_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_01 : ~halts (TM_from_str "1RB0LF_1LC1LE_1LD0LC_1LE0LG_1RE1RA_---0RE_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RE_1RD0RC_1RE0RG_1LE1LA_---0LE_0RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_02 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LD_1LA0RE_1RC1LA_0LG1LF_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RD_1RA0LE_1LC1RA_0RG1RF_0LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_03 : ~halts (TM_from_str "1RB0LG_0LB1RC_1LD0LD_0LE1LC_1RF1RE_0RA---_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_1RD0RD_0RE1RC_1LF1LE_0LA---_0LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_04 : ~halts (TM_from_str "1RB0LG_0LC1LF_1RE0LD_0LE1LD_1RF1LG_1RA0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RF_1LE0RD_0RE1RD_1LF1RG_1LA0LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_05 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LE_1RE1LA_0RA1LC_1LE1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RE_1LE1RA_0LA1RC_1RE1LB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4414_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF1RD_---1RE_1RF0RC_1RG0LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF1LD_---1LE_1LF0LC_1LG0RF_1RA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_07 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1RD_0LE1LD_1LA0RA_0RA1RA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1LD_0RE1RD_1RA0LA_0LA1LA_0RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4414_08 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LC0LD_1LF1LA_1LD0RB_0LG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0RC0RD_1RF1RA_1RD0LB_0RG1RA_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_09 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE0LG_1LB---_1RA0RD_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE0RG_1RB---_1LA0LD_1LG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_10 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RF0LD_1RE0LB_1RA0RG_1RD0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LF0RD_1LE0RB_1LA0LG_1LD0LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_11 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1LC_1LE1RB_1RA0LD_0RG1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1RD1RC_1RE1LB_1LA0RD_0LG1LD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4414_12 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0RD0LC_1LF0RF_1LG1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA1RD_0LD0RC_1RF0LF_1RG1RC_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4414_13 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0RD0LC_1LF1RG_0LA0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA1RD_0LD0RC_1RF1LG_0RA0LB_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_14 : ~halts (TM_from_str "1RB0RF_0LC0LG_0RF1LD_1RD1LE_1RC1LB_1RA0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RG_0LF1RD_1LD1RE_1LC1RB_1LA0LA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_15 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD0LB_0LE0RE_1LF1LC_1RA1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_0RD0RB_0RE0LE_1RF1RC_1LA1LE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_16 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LB_1RE0RE_0RA0RE_1LD0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RB_1LE0LE_0LA0LE_1RD0RG_1RG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1RA0LE_0RF1LA_1RD0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG0RD_1LA0RE_0LF1RA_1LD0RB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_18 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD0LG_1LD0LE_1RA1LE_0RB0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_0RD0RG_1RD0RE_1LA1RE_0LB0LC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4414_19 : ~halts (TM_from_str "1RB0RG_1LC---_0LE1RD_0RF1RC_0LF1LE_1LG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RE1LD_0LF1LC_0RF1RE_1RG0RG_1LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_20 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RF_1LE0LD_0LA0LF_0LE1LA_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LF_1RE0RD_0RA0RF_0RE1RA_1LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_21 : ~halts (TM_from_str "1RB1LB_1LC1LC_1LF0RD_1RE1LD_---1RC_0RD0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RC_1RF0LD_1LE1RD_---1LC_0LD0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_22 : ~halts (TM_from_str "1RB1LB_1LC1LC_1LF0RD_1RE1LD_---1RC_1RE0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RC_1RF0LD_1LE1RD_---1LC_1LE0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4414_23 : ~halts (TM_from_str "1RB1LC_0RC0LF_1RD1RB_1RE1RB_1LF0RG_0LA1LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RF_1LD1LB_1LE1LB_1RF0LG_0RA1RF_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4414_24 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD0RE_1LB0LG_1RF1LE_---1RC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_1RD0LE_1RB0RG_1LF1RE_---1LC_0RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
