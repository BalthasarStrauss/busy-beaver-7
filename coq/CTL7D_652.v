(* CTL7D_652.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 652) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_00 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LF1LD_1RA0LB_---0RD_0RG0LF_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RF1RD_1LA0RB_---0LD_0LG0RF_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_01 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB0LF_0RC1RG_0LE---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB0RF_0LC1LG_0RE---_1LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_02 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF0LE_1RA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF0RE_1LA0LG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_03 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF0LE_1RA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF0RE_1LA1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_04 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF1RA_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF1LA_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_05 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LG_0RF0LE_1RA0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RG_0LF0RE_1LA0LC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_06 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LG_0RF0LE_1RA0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RG_0LF0RE_1LA0LC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_07 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LG_0RF0LE_1RA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RG_0LF0RE_1LA0LE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_08 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LG_0RF0LE_1RA0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RG_0LF0RE_1LA0LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_09 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LG_0RF1RA_1RA0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RG_0LF1LA_1LA0LF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_10 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF0LE_1RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF0RE_1LA1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_11 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF0LE_1RA1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF0RE_1LA1LG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_12 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF1RA_1RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF1LA_1LA0LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_13 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF1RG_1RA---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF1LG_1LA---_1LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_652_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LC1LB_---0RF_0RG1RF_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RC1RB_---0LF_0LG1LF_0RB1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_15 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_1LE0LF_1RA1LE_0LG1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_1RE0RF_1LA1RE_0RG1RC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_652_16 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_1RF1RA_0LB1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_1LF1LA_0RB1RA_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_17 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_1RF1RA_1RB1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_1LF1LA_1LB1RA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_652_18 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RD0LB_---1RA_0RF1RE_1LB1RG_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LD0RB_---1LA_0LF1LE_1RB1LG_0LC1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_19 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RF0LD_1LE0LF_1RA1LE_1LG1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LF0RD_1RE0RF_1LA1RE_1RG1RC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_20 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RF0LD_1LE0LF_1RA1LE_1LG1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LF0RD_1RE0RF_1LA1RE_1RG1RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_21 : ~halts (TM_from_str "1RB0RE_1LC1LD_---0RB_0LE0RE_1RF0LF_1RG1LC_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_---0LB_0RE0LE_1LF0RF_1LG1RC_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_22 : ~halts (TM_from_str "1RB0RE_1LC1LD_---0RB_0LE1LD_1RF0LF_1RG1LC_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_---0LB_0RE1RD_1LF0RF_1LG1RC_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_23 : ~halts (TM_from_str "1RB0RE_1LC1LD_0LD0LB_1LE0RF_1RA1LC_1RG0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0RD0RB_1RE0LF_1LA1RC_1LG0LB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_652_24 : ~halts (TM_from_str "1RB0RE_1LC1LD_0LD1LC_1LE0LF_1RA0LD_1LG1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0RD1RC_1RE0RF_1LA0RD_1RG1LE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
