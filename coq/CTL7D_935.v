(* CTL7D_935.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 935) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_935_00 : ~halts (TM_from_str "1RB1LC_0LA1LB_0RD0LD_0RG1RE_0RF1RD_1LA0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_0LD0RD_0LG1LE_0LF1LD_1RA0LA_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_01 : ~halts (TM_from_str "1RB1LC_0LA1LC_0LD0RD_1RE0LE_1RF0LG_1LA0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RC_0RD0LD_1LE0RE_1LF0RG_1RA0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_02 : ~halts (TM_from_str "1RB1LC_0LA1LC_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RC_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_03 : ~halts (TM_from_str "1RB1LC_0LA1LC_1RD0RF_1RG1LE_---0LF_1RD0LD_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RC_1LD0LF_1LG1RE_---0RF_1LD0RD_1RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_04 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_---1RE_1RF0RD_0RA0RG_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_---1LE_1LF0LD_0LA0LG_1LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_05 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_0LA1RE_0RG1RF_0RD1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_0RA1LE_0LG1LF_0LD1RD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_06 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_0RD1RE_0RG1LF_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_0LD1LE_0LG1RF_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_07 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_0RE1RD_0LA1RF_0RG1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_0LE1LD_0RA1LF_0LG1RD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_08 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_0RG1LE_0RF1RE_0LA1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_0LG1RE_0LF1LE_0RA1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_09 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_0RG1RE_0RF1RE_0LA1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_0LG1LE_0LF1LE_0RA1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_10 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0RF_0LA1RE_0RG1RF_0RD1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0LF_0RA1LE_0LG1LF_0LD1RD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_11 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0RF_1LB1RE_0RC0RD_0RG1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0LF_1RB1LE_0LC0LD_0LG1RB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_12 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA1LG_---1LE_0RF0LB_0RA1RF_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA1RG_---1RE_0LF0RB_0LA1LF_1RE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_13 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LD1RE_1RA0LB_0RF0LE_0RG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RD1LE_1LA0RB_0LF0RE_0LG---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_14 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LD1RE_1RE0LB_0RF0LE_0RG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RD1LE_1LE0RB_0LF0RE_0LG---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_15 : ~halts (TM_from_str "1RB1LC_0LA1LE_0RD0RF_1LA0LC_---0LF_1RG0LG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RE_0LD0LF_1RA0RC_---0RF_1LG0RG_1LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_16 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RD0LB_0RE0RC_1LF1LC_0LG1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RE_1LD0RB_0LE0LC_1RF1RC_0RG1RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_17 : ~halts (TM_from_str "1RB1LC_0LA1LG_0LD0LE_1LE1RD_1RF1LA_---0RD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_0RD0RE_1RE1LD_1LF1RA_---0LD_1RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_18 : ~halts (TM_from_str "1RB1LC_0LA1LG_1LD0LE_1RE0LA_1RF0RD_1RC0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_1RD0RE_1LE0RA_1LF0LD_1LC0RB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_19 : ~halts (TM_from_str "1RB1LC_0LA1LG_1LD1LB_1RE1LB_1LF0RF_1RD0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_1RD1RB_1LE1RB_1RF0LF_1LD0LD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_20 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD0LD_0RF1LE_---0LC_1LA1RD_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD0RD_0LF1RE_---0RC_1RA1LD_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_21 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD0LD_1RF1LE_---0LC_1LB0LG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD0RD_1LF1RE_---0RC_1RB0RG_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_22 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD0LD_1RF1LE_---0LC_1LB0LG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD0RD_1LF1RE_---0RC_1RB0RG_1LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_23 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD1LB_0RF0RE_1RF0RF_1RA1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD1RB_0LF0LE_1LF0LF_1LA1LD_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_935_24 : ~halts (TM_from_str "1RB1LC_0LA1RB_0LD0RD_1RE0LE_1RF1LG_1LA0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LB_0RD0LD_1LE0RE_1LF1RG_1RA0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
