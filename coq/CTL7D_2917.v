(* CTL7D_2917.v — 21 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2917) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_00 : ~halts (TM_from_str "1RB1RG_0RC0RB_1RD1LA_1LE1RC_1LF0LE_1RC0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1LD1RA_1RE1LC_1RF0RE_1LC0RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_01 : ~halts (TM_from_str "1RB1RG_0RC1RA_0RD1RB_1RE0LA_1RF1LG_1LE---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_0LD1LB_1LE0RA_1LF1RG_1RE---_0RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_02 : ~halts (TM_from_str "1RB1RG_1LC---_0RF1LD_0LE0RA_1LC0LD_1LB1RC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LF1RD_0RE0LA_1RC0RD_1RB1LC_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2917_03 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RF1LD_0LE0RA_0RA1LB_1RA1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LF1RD_0RE0LA_0LA1RB_1LA1LD_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LE1LA_0RB0LC_1RF0LE_0RA1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RE1RA_0LB0RC_1LF0RE_0LA1RB_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2917_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LC_1LE0LA_1RF1RC_0RA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RC_1RE0RA_1LF1LC_0LA0LE_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_06 : ~halts (TM_from_str "1RB1RG_1LC1LA_1LA1RD_0RC1LE_---0LF_1RD0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_1RA1LD_0LC1RE_---0RF_1LD0RD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_07 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LE0LD_0LB1RE_0RF0RA_0RD0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_0RE0RD_0RB1LE_0LF0LA_0LD0RF_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_08 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RA0RD_0RF1LA_1LG1LD_---0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LA0LD_0LF1RA_1RG1RD_---0LG_0LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_09 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RF0LD_1LE1LD_0LC0LE_1RF0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LF0RD_1RE1RD_0RC0RE_1LF0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_10 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_1RE0LB_0RB1RF_0RD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RC_1LE0RB_0LB1LF_0LD0LA_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_11 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RA1LD_1LE0LC_1RF0RF_1RA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LA1RD_1RE0RC_1LF0LF_1LA0RD_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_12 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF1LD_0LE1LE_0LF0LD_1RA0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LF1RD_0RE1RE_0RF0RD_1LA0LC_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_13 : ~halts (TM_from_str "1RB1RG_1RC0LA_0LD1RE_1LF0RE_1LC0RF_1RA0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_0RD1LE_1RF0LE_1RC0LF_1LA0RF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_14 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0LA_1RF1LE_---0LC_0LD1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD0RA_1LF1RE_---0RC_0RD1LG_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_15 : ~halts (TM_from_str "1RB1RG_1RC0LB_1RD0RB_1LE1RA_1LF0LE_0LA1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1LD0LB_1RE1LA_1RF0RE_0RA1RA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_16 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD0RB_1LE1RA_0LF0LE_1LB0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1LD0LB_1RE1LA_0RF0RE_1RB0LD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2917_17 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD0RF_1LE0LB_1LB0LE_1RA0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1LD0LF_1RE0RB_1RB0RE_1LA0LF_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_18 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD---_---1LE_1RB0LF_1LE0LE_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD---_---1RE_1LB0RF_1RE0RE_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2917_19 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RA_1RD0RE_0RB1LF_0LE0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD1LA_1LD0LE_0LB1RF_0RE0RF_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2917_20 : ~halts (TM_from_str "1RB1RG_1RC1LE_0LD---_1LF0LE_1RG1LD_1RA0LD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_0RD---_1RF0RE_1LG1RD_1LA0RD_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
