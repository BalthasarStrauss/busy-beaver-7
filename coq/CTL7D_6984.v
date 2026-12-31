(* CTL7D_6984.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6984) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_00 : ~halts (TM_from_str "1RB0LE_1LC---_1LE1LD_1RE0RF_1RG1RD_1RE0LB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RE1RD_1LE0LF_1LG1LD_1LE0RB_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_01 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RF1LD_0RA0RF_0LB---_1RE1RD_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1LF1RD_0LA0LF_0RB---_1LE1LD_1RB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_02 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RE0RD_1LE1RC_1LF1LG_1LA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LE0LD_1RE1LC_1RF1RG_1RA1RF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6984_03 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD0RC_1LA1LE_1RG1LF_1LE1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD0LC_1RA1RE_1LG1RF_1RE1RC_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6984_04 : ~halts (TM_from_str "1RB0LE_1LC1RE_---0LD_1RE0LG_1RF0RF_1RB1RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_---0RD_1LE0RG_1LF0LF_1LB1LG_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_05 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RE0RD_0LD1RC_1LF1LC_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LE0LD_0RD1LC_1RF1RC_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6984_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RF_1LA1RG_1LD1LE_0RE0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0LF_1RA1LG_1RD1RE_0LE0LA_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6984_07 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD0RE_1LE1LE_1RC0LF_0RA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_1RD0LE_1RE1RE_1LC0RF_0LA0RG_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_08 : ~halts (TM_from_str "1RB0LF_0RC0LC_0LD0RD_1LE0LG_1RA1LC_0LE0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_0RD0LD_1RE0RG_1LA1RC_0RE0LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_09 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_1LE0RG_0RB1LA_0LA---_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_1RE0LG_0LB1RA_0RA---_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_10 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LC1RD_1RF0LE_---1RB_0LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RC1LD_1LF0RE_---1LB_0RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_11 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LA_0RD1RE_0RF---_0LG0LD_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RA_0LD1LE_0LF---_0RG0RD_1LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LF1LA_0RD1RE_0RB---_0LA0LG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RF1RA_0LD1LE_0LB---_0RA0RG_1LC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0LA_1LE1LD_1RF0LC_0RG1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0RA_1RE1RD_1LF0RC_0LG1LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_14 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD1LA_0RD1RE_0RE1RF_0RG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD1RA_0LD1LE_0LE1LF_0LG---_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_15 : ~halts (TM_from_str "1RB0LG_1LC0LD_0RE0LD_1RE1LA_0RE1RF_0RG---_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0LE0RD_1LE1RA_0LE1LF_0LG---_0RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_16 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RD0LC_0RD0RE_1RF---_1LG0LC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1LD0RC_0LD0LE_1LF---_1RG0RC_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_17 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD0LF_---1LE_1LA1LF_0RA1LC_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_0RD0RF_---1RE_1RA1RF_0LA1RC_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6984_18 : ~halts (TM_from_str "1RB0RA_0LC0RD_1RB1LA_1RE---_0LF1RC_0LG1LE_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LD_1LB1RA_1LE---_0RF1LC_0RG1RE_1RB0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6984_19 : ~halts (TM_from_str "1RB0RA_0LC1LC_1RF1LD_1LE0LG_0LB1LB_1RA---_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RC_1LF1RD_1RE0RG_0RB1RB_1LA---_1RF1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_20 : ~halts (TM_from_str "1RB0RA_1LC0RE_---0LD_0LE0RD_1RF1LG_1RA0RG_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_---0RD_0RE0LD_1LF1RG_1LA0LG_0RB0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_21 : ~halts (TM_from_str "1RB0RA_1RC0RC_0LD0RD_0RA1LE_0LG0LF_1LC0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_0RD0LD_0LA1RE_0RG0RF_1RC0RF_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_22 : ~halts (TM_from_str "1RB0RB_0LC0RC_0RG1LD_1LE0LF_1RF---_1LB0LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LC_0LG1RD_1RE0RF_1LF---_1RB0RF_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_23 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_1LE0RA_0LA0LF_0LG1RD_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LA_1RE0LA_0RA0RF_0RG1LD_1LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6984_24 : ~halts (TM_from_str "1RB0RC_1RC0RA_0LD0RD_0RA1LE_0LG0LF_1LC0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_0RD0LD_0LA1RE_0RG0RF_1RC0RF_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
