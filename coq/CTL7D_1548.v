(* CTL7D_1548.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1548) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_00 : ~halts (TM_from_str "1RB1RD_0LC1LE_1RA1LC_1LD0RE_0RG0RF_1LF0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RE_1LA1RC_1RD0LE_0LG0LF_1RF0RC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_01 : ~halts (TM_from_str "1RB1RD_0LC1LF_---0RD_0RE1RD_1LF0LB_1LG0LE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RF_---0LD_0LE1LD_1RF0RB_1RG0RE_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_02 : ~halts (TM_from_str "1RB1RD_0LC1LG_0RE0LD_1LB0RC_1RF---_0LA1RA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RG_0LE0RD_1RB0LC_1LF---_0RA1LA_1RD0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_03 : ~halts (TM_from_str "1RB1RD_0LC1LG_0RE0LD_1LB0RC_1RF---_1LB1RA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RG_0LE0RD_1RB0LC_1LF---_1RB1LA_1RD0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_04 : ~halts (TM_from_str "1RB1RD_0LC1LG_1RA1LC_1RE0RC_1LF1RA_0LC0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RG_1LA1RC_1LE0LC_1RF1LA_0RC0RB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1548_05 : ~halts (TM_from_str "1RB1RD_0LC1RA_0LA1LA_0LF0RE_0RF1RG_1LB0RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LA_0RA1RA_0RF0LE_0LF1LG_1RB0LF_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_06 : ~halts (TM_from_str "1RB1RD_0LC1RA_0LD1LC_0LE0LF_0RF0RA_1LG1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LA_0RD1RC_0RE0RF_0LF0LA_1RG1RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_07 : ~halts (TM_from_str "1RB1RD_0LC1RA_0RA1LC_0LB0LE_0LF1LD_1RG---_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LA_0LA1RC_0RB0RE_0RF1RD_1LG---_0LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_08 : ~halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_0RB1RE_1LF1LG_---0LD_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LA_1LB1RC_0LB1LE_1RF1RG_---0RD_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_09 : ~halts (TM_from_str "1RB1RD_0LC1RB_1RA1LA_1LE0RD_1LF0LG_0LE1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LB_1LA1RA_1RE0LD_1RF0RG_0RE1RC_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_10 : ~halts (TM_from_str "1RB1RD_0LC1RD_1LE0RD_1LB0RE_1RF0LE_1RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LD_1RE0LD_1RB0LE_1LF0RE_1LA0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_11 : ~halts (TM_from_str "1RB1RD_0LC1RF_---0RD_1LE1RG_1LA1LG_1RC1LC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_---0LD_1RE1LG_1RA1RG_1LC1RC_0RE0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_12 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LD0LC_1RE0LF_---0RA_1LG1LD_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_1RD0RC_1LE0RF_---0LA_1RG1RD_0LA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_13 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LD0LC_1RE0LF_---0RA_1LG1LD_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_1RD0RC_1LE0RF_---0LA_1RG1RD_1RC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1548_14 : ~halts (TM_from_str "1RB1RD_0LC1RF_1RB1LD_1RA0LE_---0LB_1LE0RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_1LB1RD_1LA0RE_---0RB_1RE0LG_0LA1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1548_15 : ~halts (TM_from_str "1RB1RD_0LC1RF_1RB1LD_1RA0LE_---0LB_1LE0RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_1LB1RD_1LA0RE_---0RB_1RE0LG_0LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_16 : ~halts (TM_from_str "1RB1RD_0LC1RG_1RE0LD_1LC0RF_1RB0RC_1LB---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LG_1LE0RD_1RC0LF_1LB0LC_1RB---_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_17 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0LA_0RE0RF_1LF1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0LD0RA_0LE0LF_1RF1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_18 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0LF_1RE1RG_1LC0RF_1LE0LF_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0LD0RF_1LE1LG_1RC0LF_1RE0RF_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1548_19 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RG_1LE1LG_1LF0LE_1LG0LF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0LD0LG_1RE1RG_1RF0RE_1RG0RF_1LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_20 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0LD_1LE1LF_1RF0LE_1LC0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD0RD_1RE1RF_1LF0RE_1RC0LG_1LA0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_21 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RF_0RE1LG_1LF0LD_1RC1LF_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LF_0LE1RG_1RF0RD_1LC1RF_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_22 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RF_1LE0LD_1LF1LE_0RG0LD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LF_1RE0RD_1RF1RE_0LG0RD_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_23 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1LC_1LE0LC_1RF0LE_0RG1RF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1RC_1RE0RC_1LF0RE_0LG1LF_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1548_24 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1LF_1LE0LG_0LA1LD_1RA0LD_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1RF_1RE0RG_0RA1RD_1LA0RD_0RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
