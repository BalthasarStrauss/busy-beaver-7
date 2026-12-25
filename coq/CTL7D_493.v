(* CTL7D_493.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 493) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_00 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RA_0LE0RA_0LA1LB_0RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LA_0RE0LA_0RA1RB_0LC1RG_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_493_01 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RA_0LE0RA_0LA1LF_0RC0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LA_0RE0LA_0RA1RF_0LC0RD_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_493_02 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RB_1LE0LF_0RC0LD_1LA1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LB_1RE0RF_0LC0RD_1RA1LB_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_493_03 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RB_1LE0LF_0RF0LD_1LA1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LB_1RE0RF_0LF0RD_1RA1LB_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_04 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_1RG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_05 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD0LF_1RE1RG_1LF0RA_1RE0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1LD0RF_1LE1LG_1RF0LA_1LE0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_06 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD1LA_0RE---_1RF1LF_1LE0RA_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1LD1RA_0LE---_1LF1RF_1RE0LA_0RC0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_07 : ~halts (TM_from_str "1RB0LG_0RC1RG_1LD1RF_1LE0LD_1LF0LB_1RC0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_1RD1LF_1RE0RD_1RF0RB_1LC0LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_08 : ~halts (TM_from_str "1RB0LG_0RC1RG_1RD0LA_1LE0RF_1LB0LD_1LD1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_1LD0RA_1RE0LF_1RB0RD_1RD1LA_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_09 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RF1RD_1LE0RC_0LA0LD_1LB0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_0LF1LD_1RE0LC_0RA0RD_1RB0LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_10 : ~halts (TM_from_str "1RB0LG_1LB0RC_1LE0RD_1LA1RC_0RD0LF_1LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1RE0LD_1RA1LC_0LD0RF_1RG---_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_11 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD0LD_1RE1LF_0RF---_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1LD0RD_1LE1RF_0LF---_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_12 : ~halts (TM_from_str "1RB0LG_1LB1RC_0RA1RD_0RE0LA_0RF---_0RB1LA_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_0LA1LD_0LE0RA_0LF---_0LB1RA_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_13 : ~halts (TM_from_str "1RB0LG_1LB1RC_1LC0RD_0LD1RE_0RF1RC_1LG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_1RC0LD_0RD1LE_0LF1LC_1RG---_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_14 : ~halts (TM_from_str "1RB0LG_1LB1RC_1LC0RD_0LE1RE_0RF1RC_1LG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_1RC0LD_0RE1LE_0LF1LC_1RG---_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_15 : ~halts (TM_from_str "1RB0LG_1LB1RC_1LE0LD_---1RE_0RF1LA_1LA0RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_1RE0RD_---1LE_0LF1RA_1RA0LA_0RC1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_16 : ~halts (TM_from_str "1RB0LG_1LC---_0LD0LC_1RE0RA_1RF0RC_1RA0RC_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_0RD0RC_1LE0LA_1LF0LC_1LA0LC_1LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_17 : ~halts (TM_from_str "1RB0LG_1LC---_0LD0LC_1RE0RA_1RF0RC_1RA1RE_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_0RD0RC_1LE0LA_1LF0LC_1LA1LE_1LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_18 : ~halts (TM_from_str "1RB0LG_1LC---_0LE1RD_1RG0RE_1LF1LG_1RC0LF_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_0RE1LD_1LG0LE_1RF1RG_1LC0RF_0LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_19 : ~halts (TM_from_str "1RB0LG_1LC---_0LG1LD_1RE1RF_1RA0RF_1RD1LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_0RG1RD_1LE1LF_1LA0LF_1LD1RG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_20 : ~halts (TM_from_str "1RB0LG_1LC---_1LA1LD_1RE1LD_1LF0RD_1RD0LC_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RA1RD_1LE1RD_1RF0LD_1LD0RC_0RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_21 : ~halts (TM_from_str "1RB0LG_1LC---_1LE0RD_1RC1LD_1RD0LF_1LA1LD_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RE0LD_1LC1RD_1LD0RF_1RA1RD_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_22 : ~halts (TM_from_str "1RB0LG_1LC---_1RD1LC_1LE0RC_1RC0LF_1LA1LC_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LD1RC_1RE0LC_1LC0RF_1RA1RC_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_493_23 : ~halts (TM_from_str "1RB0LG_1LC---_1RF0LD_1RE0LC_0RC0LF_1RA1RF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LF0RD_1LE0RC_0LC0RF_1LA1LF_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_493_24 : ~halts (TM_from_str "1RB0LG_1LC0LA_---1LD_1RE1RB_1RF0RF_1LB0RD_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_---1RD_1LE1LB_1LF0LF_1RB0LD_1RD1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
