(* CTL7D_3784.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3784) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_00 : ~halts (TM_from_str "1RB0RA_1LC0LB_1LE0LD_1RC1RF_0RD0LB_0LA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_1RE0RD_1LC1LF_0LD0RB_0RA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_01 : ~halts (TM_from_str "1RB0RA_1LC0LC_1RD1LB_0LC1RE_1RG1LF_0RD1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RC_1LD1RB_0RC1LE_1LG1RF_0LD1LF_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD1LB_0LE0LF_1RA1LD_1LG0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1RD1RB_0RE0RF_1LA1RD_1RG0RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LB0LD_1LE1LG_1LF0RF_1RA1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RB0RD_1RE1RG_1RF0LF_1LA1RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_04 : ~halts (TM_from_str "1RB0RA_1LC1LE_0RD1LB_1RA1RD_0LG1LF_0LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0LD1RB_1LA1LD_0RG1RF_0RA0RE_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LG1RD_1LE0LC_0LF1LD_1LB---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RG1LD_1RE0RC_0RF1RD_1RB---_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3784_06 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1LA_1LE0LD_1LF0LD_1RF0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1LD1RA_1RE0RD_1RF0RD_1LF0RB_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_07 : ~halts (TM_from_str "1RB0RB_0LC1RC_0RA1RD_1LE0RG_1LF0LE_0LC0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LC_0LA1LD_1RE0LG_1RF0RE_0RC0RF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3784_08 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RA_0RB0LF_1LF---_0RG1LC_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1RD1LA_0LB0RF_1RF---_0LG1RC_1RE1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3784_09 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RE_0LE1RD_---1RF_1LG0LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD1LE_0RE1LD_---1LF_1RG0RF_0LB1RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_10 : ~halts (TM_from_str "1RB0RB_1LC---_0RG0LD_1LE0LA_0LF0RF_1RC1RB_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_0LG0RD_1RE0RA_0RF0LF_1LC1LB_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_11 : ~halts (TM_from_str "1RB0RB_1LC0LE_1LD0RA_0LA0LC_1RA0LF_0LG1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_1RD0LA_0RA0RC_1LA0RF_0RG1LE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_12 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LC0LD_1RE0LF_0RA0RG_1RD1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RC0RD_1LE0RF_0LA0LG_1LD1LC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_13 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RA_1LG1LE_0LF---_0LD1LD_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RD1LA_1RG1RE_0RF---_0RD1RD_0RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_14 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD0LC_0LE0RA_1LA0LG_1RD0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD0RC_0RE0LA_1RA0RG_1LD0LC_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_15 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LD1RA_0LE1LC_1LF---_0LA1LD_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RD1LA_0RE1RC_1RF---_0RA1RD_0LG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_16 : ~halts (TM_from_str "1RB0RB_1LC1LD_0RD1LB_1RF0RE_1RC1RA_0RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0LD1RB_1LF0LE_1LC1LA_0LG0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_17 : ~halts (TM_from_str "1RB0RB_1LC1LD_1LD0LB_1RE0RG_0LE0RF_1RA0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_1RD0RB_1LE0LG_0RE0LF_1LA0LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_18 : ~halts (TM_from_str "1RB0RB_1LC1LG_0LA1RD_0RB1LE_---0LF_1RA0LD_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_0RA1LD_0LB1RE_---0RF_1LA0RD_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_19 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE1LD_0LC0LE_1RB1LF_0LG0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE1RD_0RC0RE_1LB1RF_0RG0LC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_20 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_0RB1LE_---0LF_1LG0LD_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_0LB1RE_---0RF_1RG0RD_0LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_21 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1RB1LF_0RG1RD_1RF0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1LB1RF_0LG1LD_1LF0RC_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_22 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RF0LD_1RE0LE_0RB1LG_0LA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0LF0RD_1LE0RE_0LB1RG_0RA1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3784_23 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LC_1LE0LA_0RF---_1RA0LG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RC_1RE0RA_0LF---_1LA0RG_1LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3784_24 : ~halts (TM_from_str "1RB0RB_1LC1RG_---1LD_1RE0LD_1RF1LE_1RA0RE_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_---1RD_1LE0RD_1LF1RE_1LA0LE_1LD0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
