(* CTL7D_2477.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2477) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_0RB0LA_0RE1RF_---0LB_1LF1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_0LB0RA_0LE1LF_---0RB_1RF1LG_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2477_01 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD0LA_1LA1RE_0RG0RF_1LB1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RF_1LD0RA_1RA1LE_0LG0LF_1RB1LD_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LA_1RE1RB_1RF0RG_---1RE_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RA_1LE1LB_1LF0LG_---1LE_0LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0LF_1RE1RF_---1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0RF_1LE1LF_---1LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_04 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LD_1RG0LB_0RF---_1RD0RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RD_1LG0RB_0LF---_1LD0LC_0LA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2477_05 : ~halts (TM_from_str "1RB1LC_1LB0RA_1LD0LG_1LA1RE_---0LF_0LC0RG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0LA_1RD0RG_1RA1LE_---0RF_0RC0LG_0RD1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_06 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LE1LD_0LC0RB_1RD1LB_0LD0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RE1RD_0RC0LB_1LD1RB_0RD0LG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2477_07 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LG0LD_0LE1RG_1RF0RA_0RB---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RG0RD_0RE1LG_1LF0LA_0LB---_1LE1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_08 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RF0LD_1RE0LE_0RB1LG_1RA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1LF0RD_1LE0RE_0LB1RG_1LA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_09 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LA0LD_1RE1LA_0LD---_0RG0RD_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RA0RD_1LE1RA_0RD---_0LG0LD_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_10 : ~halts (TM_from_str "1RB1LC_1RC0RE_1RD0LF_1RE0LD_1LF1RE_0LG1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1LD0RF_1LE0RD_1RF1LE_0RG1RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_11 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1LG_0LE1LA_0LB0LE_0LB1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1RG_0RE1RA_0RB0RE_0RB1LF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_12 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0RE_1LA1RA_1RE0LF_1LD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0LE_1RA1LA_1LE0RF_1RD0LB_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_13 : ~halts (TM_from_str "1RB1LD_0LC---_1RE0LD_1RE0LG_0RF0RC_1LG0RA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1LE0RD_1LE0RG_0LF0LC_1RG0LA_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_14 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RA1LC_---1LE_0LF0LE_1LA0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1LA1RC_---1RE_0RF0RE_1RA0LG_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_15 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RG_1LE1LA_0RF1LF_0LA0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD1LG_1RE1RA_0LF1RF_0RA0RG_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_16 : ~halts (TM_from_str "1RB1LD_0RC0LA_0LD1RF_1LE1LA_0LA0RD_---1RG_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_0RD1LF_1RE1RA_0RA0LD_---1LG_0LE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_17 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_1LE0RA_0LA1LE_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LF_1RE0LA_0RA1RE_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_18 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD0LA_0LE0RB_---1LF_1LG1LF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_1LD0RA_0RE0LB_---1RF_1RG1RF_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_19 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0LE_0LA0RA_1LE1LF_0LG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD0RE_0RA0LA_1RE1RF_0RG---_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2477_20 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD0RE_0LE1LA_1LA1LF_1RB0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD0LE_0RE1RA_1RA1RF_1LB0RG_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_21 : ~halts (TM_from_str "1RB1LD_1LC---_0LE0LD_1RC0LA_1RG1RF_1RE0RD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_0RE0RD_1LC0RA_1LG1LF_1LE0LD_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_22 : ~halts (TM_from_str "1RB1LD_1LC---_1RF1RA_1RE0LD_1RC1RF_0RG1RE_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1LF1LA_1LE0RD_1LC1LF_0LG1LE_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_23 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RA0LB_1LB1LA_0RA1RF_0RG1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LA0RB_1RB1RA_0LA1LF_0LG1LC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2477_24 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RA0LB_0LE---_1LA0RB_1RG0LB_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LA0RB_0RE---_1RA0LB_1LG0RB_0LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
