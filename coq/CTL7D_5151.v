(* CTL7D_5151.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5151) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_00 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RD_1LE1RA_1LG0LF_0LE1RE_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LD_1RE1LA_1RG0RF_0RE1LE_0LD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_01 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD0RA_1LB0RB_1LD1LF_0LB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_1LD0LA_1RB0LB_1RD1RF_0RB1RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_02 : ~halts (TM_from_str "1RB0RD_1LC0LC_---1RA_1RE1RC_1LE1LF_1LG1LF_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_---1LA_1LE1LC_1RE1RF_1RG1RF_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_03 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RF1LD_0LE0LB_0RB1RB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LF1RD_0RE0RB_0LB1LB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_04 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RF1LD_1RE0LB_0LB1LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1LF1RD_1LE0RB_0RB1RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE1LD_1LC0LB_---1RF_0RA1RE_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1LE1RD_1RC0RB_---1LF_0LA1LE_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE1LD_1LC0LB_---1RF_0RA1RE_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1LE1RD_1RC0RB_---1LF_0LA1LE_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_07 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RE1LA_0RC0LF_1LA0RG_1LD0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1LE1RA_0LC0RF_1RA0LG_1RD0RC_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5151_08 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RE1LA_0RC0LF_1LA0RG_1LD0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1LE1RA_0LC0RF_1RA0LG_1RD0RC_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_09 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LD_1LE1LB_1RF1RA_1LC0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RD0RD_1RE1RB_1LF1LA_1RC0LE_---0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_10 : ~halts (TM_from_str "1RB0RD_1RC0RD_0LD1LA_1RG0LE_0LC1LF_1LD---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_0RD1RA_1LG0RE_0RC1RF_1RD---_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_11 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LA1LG_1RA0LE_1LF---_1LA0LC_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_1RA1RG_1LA0RE_1RF---_1RA0RC_1RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5151_12 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LD0RG_---1LE_1LB0LF_0LE1LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LC_1RD0LG_---1RE_1RB0RF_0RE1RF_1LA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_13 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD1RF_1LE---_0LA1LF_1LG1RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1LD1LF_1RE---_0RA1RF_1RG1LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5151_14 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RE1RD_1LB---_0RF1RG_1RG0LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RB_1LE1LD_1RB---_0LF1LG_1LG0RE_0LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_15 : ~halts (TM_from_str "1RB0RE_0LC1RG_---1LD_1RE0LF_1RA0LD_0LG0LE_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LG_---1RD_1LE0RF_1LA0RD_0RG0RE_0LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5151_16 : ~halts (TM_from_str "1RB0RE_0RC0RG_0RD1RA_1LD1RA_1RC0LF_1LE0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_0LD1LA_1RD1LA_1LC0RF_1RE0RE_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_17 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD---_1LE0RA_1RD0LF_0LB0RC_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD---_1RE0LA_1LD0RF_0RB0LC_0RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_18 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RG_1RE---_1LF0LB_1RC1LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LG_1LE---_1RF0RB_1LC1RE_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_19 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD1LB_0LE0LG_0RA0LE_0LG1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1RD1RB_0RE0RG_0LA0RE_0RG1LE_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_20 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD0RD_1LE1LB_1RF0LD_---1RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD0LD_1RE1RB_1LF0RD_---1LG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_21 : ~halts (TM_from_str "1RB0RE_1LC1LB_---1LD_0LE0LA_1RF0LG_1RA0LC_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_---1RD_0RE0RA_1LF0RG_1LA0RC_1RF1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_22 : ~halts (TM_from_str "1RB0RE_1LC1LE_---0LD_1RA0LG_1LF0RF_0LA1LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_---0RD_1LA0RG_1RF0LF_0RA1RD_1RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_23 : ~halts (TM_from_str "1RB0RE_1LC1LE_---0LD_1RA0LG_1LF0RF_0LA1LD_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_---0RD_1LA0RG_1RF0LF_0RA1RD_1RB1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5151_24 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LB_0RA0LC_1RF---_1RD0RG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RD0RB_0LA0RC_1LF---_1LD0LG_1LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
