(* CTL7D_1049.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1049) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_00 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_1RF0LE_0LF0LC_1LB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_1LF0RE_0RF0RC_1RB1RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_01 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0RG0LA_1LA0RF_0LA0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0LG0RA_1RA0LF_0RA0LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1049_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RF_1LD0LE_0LC0LB_0RG0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LF_1RD0RE_0RC0RB_0LG0LB_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1049_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1RD_1RF0LE_1RD1LD_---1RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1LD_1LF0RE_1LD1RD_---1LG_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD0RG_0LE0LF_1RC0LA_1LA1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1LD0LG_0RE0RF_1LC0RA_1RA1RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_05 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD0RG_1LE1LD_1RF0LA_---0RB_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1LD0LG_1RE1RD_1LF0RA_---0LB_0RE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_06 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD1LB_1LC1RE_0LF0RD_---0LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1LD1RB_1RC1LE_0RF0LD_---0RG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_07 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD1RE_0LA0LE_1RA0LF_1RD1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1LD1LE_0RA0RE_1LA0RF_1LD1RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RC_1LF0LE_1LF0LG_1RC0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LC_1RF0RE_1RF0RG_1LC0RA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0LC_1LE0RB_0LF---_0LA1LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0LD0RC_1RE0LB_0RF---_0RA1RG_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0LC_1LE0RB_0LF---_0LA1LG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0LD0RC_1RE0LB_0RF---_0RA1RG_0LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0LD_0LE0RA_1LF0LG_0LA0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0LD0RD_0RE0LA_1RF0RG_0RA0RC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RC0LA_0RF1RF_1RB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA1LE_1LC0RA_0LF1LF_1LB0RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LC1RA_---0LE_1LG1LF_0RB0LD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RC1LA_---0RE_1RG1RF_0LB0RD_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_14 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RF_1RB1LE_0LF1LA_1LG0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0RA0LF_1LB1RE_0RF1RA_1RG0RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_15 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA1RA_0LG0LE_1LA0LF_0LA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0RA1LA_0RG0RE_1RA0RF_0RA0LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_16 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA1RA_1LF0LE_1LA0LF_0LA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0RA1LA_1RF0RE_1RA0RF_0RA0LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_17 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0RA_0LA1LE_1LC1LF_1LG---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0LA_0RA1RE_1RC1RF_1RG---_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_18 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0RE_1LF0LC_0RB0LE_0LE0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0LE_1RF0RC_0LB0RE_0RE0RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_19 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0RG_---0LE_1LF0LF_0LG0LA_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0LG_---0RE_1RF0RF_0RG0RA_0RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_20 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0RG_---0LE_1LF1LF_0LG0LA_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0LG_---0RE_1RF1RF_0RG0RA_0RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1049_21 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD0LF_1RF1LE_0LC1LC_0RA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD0RF_1LF1RE_0RC1RC_0LA1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1049_22 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD0RF_1LF0LE_1RA1LE_0RG1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD0LF_1RF0RE_1LA1RE_0LG1RF_---0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1049_23 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD0RF_1LF0LE_1RA1LE_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD0LF_1RF0RE_1LA1RE_1LG1RF_---1LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1049_24 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD0RF_1RF0LE_1RA1LE_0RG1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD0LF_1LF0RE_1LA1RE_0LG1RF_---0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
