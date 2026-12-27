(* CTL7D_4300.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4300) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_00 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RB_1LF1LE_1RA0LD_0RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LB_1RF1RE_1LA0RD_0LA1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_01 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD1RA_1RE0RB_0LF1RD_0LA1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD1LA_1LE0LB_0RF1LD_0RA1RA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RB_1LE0RC_1LD1LA_1LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LB_1RE0LC_1RD1RA_1RA0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_03 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RA_1LE1LF_1LA0LE_1LE1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LA_1RE1RF_1RA0RE_1RE1RG_0RE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_04 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD---_0LE1LB_1LF0RE_1LA0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD---_0RE1RB_1RF0LE_1RA0RE_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_05 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RB_1LE1RC_1LA0LE_0LG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1LD0LB_1RE1LC_1RA0RE_0RG0RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_06 : ~halts (TM_from_str "1RB0LG_0LC---_0RA1RD_1RE0LG_1RF0RD_1LG0RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_0LA1LD_1LE0RG_1LF0LD_1RG0LC_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_07 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD1LC_0LE0LA_0RA0LG_0RA1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RD1RC_0RE0RA_0LA0RG_0LA1LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_08 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD1LC_0LE0LA_1RA0LA_0RA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RD1RC_0RE0RA_1LA0RA_0LA0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_09 : ~halts (TM_from_str "1RB0LG_0LC1LB_0RD1LA_1RE0LB_0LC0RF_---1RC_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_0LD1RA_1LE0RB_0RC0LF_---1LC_1LG1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_10 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_1RE1RF_1RA1LD_---0RG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1LD1RA_1LE1LF_1LA1RD_---0LG_1LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_11 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0RD_1LB1RA_1RF0LG_---1RG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1RA0LD_1RB1LA_1LF0RG_---1LG_0LD1RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_12 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LC0RD_0RB1LE_1RD1LD_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RC0LD_0LB1RE_1LD1RD_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4300_13 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LF0RD_0RE0RE_1RC0LF_1LE0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1RF0LD_0LE0LE_1LC0RF_1RE0RB_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_14 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LB1LA_0LE0LD_1RE1RF_1LB0RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_0RB1RA_0RE0RD_1LE1LF_1RB0LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_15 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RD0LD_1LE0RB_1RF0RA_0RG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1LD0RD_1RE0LB_1LF0LA_0LG1LE_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4300_16 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RD0LB_0LA1RE_1RF---_1RG1RA_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LD0RB_0RA1LE_1LF---_1LG1LA_1RA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_17 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RC_1LG1LE_1RB0LF_0RG---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LC_1RG1RE_1LB0RF_0LG---_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_18 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RB_1LC0LE_1LF0LE_1LA0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD1LB_1RC0RE_1RF0RE_1RA0RF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_19 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0RG_0LE0RB_---1RF_1LG1LD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD0LG_0RE0LB_---1LF_1RG1RD_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_20 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0RG_1LE0RB_---0LF_1LG1LD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD0LG_1RE0LB_---0RF_1RG1RD_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_21 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LC1RD_0LG0LE_0RA0LF_1LE1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RC1LD_0RG0RE_0LA0RF_1RE1RF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_22 : ~halts (TM_from_str "1RB0LG_1RC0RG_1RD---_0RE1RA_0LF1RG_1LA0LE_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1LD---_0LE1LA_0RF1LG_1RA0RE_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4300_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0LD_0LF0RE_0RA1LC_1LA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0RD_0RF0LE_0LA1RC_1RA0RC_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4300_24 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RB_0LA1LE_---1LF_1LB1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LB_0RA1RE_---1RF_1RB1RD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
