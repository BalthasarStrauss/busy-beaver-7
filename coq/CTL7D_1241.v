(* CTL7D_1241.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1241) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_00 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD---_1LE1RD_1LB1LA_0RB0LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD---_1RE1LD_1RB1RA_0LB0RG_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_01 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0LE_1LD1RC_---0LA_1RG0LF_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0RE_1RD1LC_---0RA_1LG0RF_0LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1241_02 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD1LF_0RE0LD_1RF---_1RG0RA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD1RF_0LE0RD_1LF---_1LG0LA_1RB1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1241_03 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD1RE_0RE0LD_1RF---_1RG0RA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD1LE_0LE0RD_1LF---_1LG0LA_1RB1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1241_04 : ~halts (TM_from_str "1RB1LF_1RC0LB_1RD0RG_1LE0RF_---1LB_0RG1RF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1LD0LG_1RE0LF_---1RB_0LG1LF_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_05 : ~halts (TM_from_str "1RB1LF_1RC0LB_1RD1LA_0RE1RF_1RF0RG_1LA0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1LD1RA_0LE1LF_1LF0LG_1RA0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_06 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD1RA_---1LE_1RG1LA_0RB0LG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RC_1RD1LA_---1RE_1LG1RA_0LB0RG_1RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_07 : ~halts (TM_from_str "1RB1LF_1RC0LC_1RD0LD_1RE0RG_1LA---_1RA0LB_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RC_1LD0RD_1LE0LG_1RA---_1LA0RB_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_08 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD1RB_1RE0LA_1LB0RG_1LA1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_0LD1LB_1LE0RA_1RB0LG_1RA1RB_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_09 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LB---_0LA1RE_1RD1RG_1LA0LB_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1RB---_0RA1LE_1LD1LG_1RA0RB_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_10 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LB0RE_---1RE_0LA0RC_0LG1RB_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1RB0LE_---1LE_0RA0LC_0RG1LB_1RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_11 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RC_0LE0LA_0RB1LA_1RE1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1LD0LC_0RE0RA_0LB1RA_1LE1RG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_12 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD1LC_1RE1RA_1LF1RG_1LD0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_1LD1RC_1LE1LA_1RF1LG_1RD0RF_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_13 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD1RG_0LE1LD_0RF0LA_0LA1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD1LG_0RE1RD_0LF0RA_0RA1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_14 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RB_1LE0LG_1RA0LA_0LD1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LB_1RE0RG_1LA0RA_0RD1RB_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_15 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RB_1LE0RB_1LA1LB_1LG1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LB_1RE0LB_1RA1RB_1RG1RD_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1241_16 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RB_1LE0RB_1LA1LB_1LG1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LB_1RE0LB_1RA1RB_1RG1RD_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_17 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RC_1RE0RB_1LF1RG_1LB1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LC_1LE0LB_1RF1LG_1RB1RA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_18 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RE_1LB1RB_1LA0RD_---1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LE_1RB1LB_1RA0LD_---1RG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_19 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD0RD_0RE0LC_1LA1RF_0RB1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD0LD_0LE0RC_1RA1LF_0LB1LG_---0LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_20 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0LA_1LB1RG_1LA1LC_---1LE_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0RA_1RB1LG_1RA1RC_---1RE_0RF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_21 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RF_1LB1RA_0LB1LE_1RG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LF_1RB1LA_0RB1RE_1LG0RA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1241_22 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RF_1LE1RG_1LB0LB_1RC---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LF_1RE1LG_1RB0RB_1LC---_0LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1241_23 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1RC_1LB0RC_---0LA_1LB1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD1LC_1RB0LC_---0RA_1RB1RG_0RF1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1241_24 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1RF_1LB1LD_1LB1LC_1RG0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD1LF_1RB1RD_1RB1RC_1LG0LC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
