(* CTL7D_6977.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6977) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6977_00 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RA_---1LB_0RG1RF_1LB0RF_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1LA_---1RB_0LG1LF_1RB0LF_1LF0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6977_01 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA0LD_1LA1LG_---1RD_0RC1RC_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA0RD_1RA1RG_---1LD_0LC1LC_0RD1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_02 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RG_1LE0LE_1LA0LD_0RB---_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LG_1RE0RE_1RA0RD_0LB---_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_03 : ~halts (TM_from_str "1RB0RG_0LC0LA_---1LD_1LE1LD_1RF0LB_1LG1RF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_---1RD_1RE1RD_1LF0RB_1RG1LF_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_04 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RD0RB_1LE1RF_0LB1RF_0RA1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LD0LB_1RE1LF_0RB1LF_0LA1RB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_05 : ~halts (TM_from_str "1RB1LB_1RC---_1LD1RG_0LD1LE_1RF0LE_1LA0RD_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_1RD1LG_0RD1RE_1LF0RE_1RA0LD_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_06 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0LG_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0RG_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6977_07 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LD_1LA1RD_0LC0RF_0RG0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RD_1RA1LD_0RC0LF_0LG0LB_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6977_08 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD1RG_1LE0RA_1LF1RE_0LB1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD1LG_1RE0LA_1RF1LE_0RB1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RA_0LA0LE_1LA1LD_0RD0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LA_0RA0RE_1RA1RD_0LD0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_10 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD1LG_0LE0RE_1LA0LF_1LD0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD1RG_0RE0LE_1RA0RF_1RD0LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_11 : ~halts (TM_from_str "1RB1LF_1LC0RC_---1RD_1LG1RE_1LA0RG_0LC1RB_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_---1LD_1RG1LE_1RA0LG_0RC1LB_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_12 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LD1LB_1LE0LB_0RB---_0LD0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_0RD1RB_1RE0RB_0LB---_0RD0LG_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_13 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD1RE_1RA0RC_0RC1RD_1RA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD1LE_1LA0LC_0LC1LD_1LA1RG_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_14 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RF_1RB1LA_1LF0RD_---0LA_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1RD0LF_1LB1RA_1RF0LD_---0RA_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6977_15 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LD0LC_1LE1RD_0LF1RA_1LG---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0RD0RC_1RE1LD_0RF1LA_1RG---_0LB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_16 : ~halts (TM_from_str "1RB1LG_1RC1LA_1RD0LC_1LE1RF_1RB0RD_0RD1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1LD0RC_1RE1LF_1LB0LD_0LD1LE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_17 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RD_1LE1LF_1RA0LC_---1LG_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LD_1RE1RF_1LA0RC_---1RG_0RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_18 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA0RD_0RF0LE_1RD0LG_---0RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA0LD_0LF0RE_1LD0RG_---0LG_0LB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_19 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LF1RE_0RG0LC_0RB0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RF1LE_0LG0RC_0LB0RD_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_20 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LG0RE_---0RF_0RB0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RG0LE_---0LF_0LB0RG_1LD0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_21 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RD1RE_0RG1LA_0RB0LF_0LE1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LD1LE_0LG1RA_0LB0RF_0RE1LD_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_22 : ~halts (TM_from_str "1RB1RB_1LC0LE_1LD1LC_1RE1LF_0RA1RE_0LC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_1RD1RC_1LE1RF_0LA1LE_0RC1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_23 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD0LB_1LE1LD_1RF0LC_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_0RD0RB_1RE1RD_1LF0RC_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6977_24 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LC1LA_0RG0RE_---0RF_0RC0LC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RC1RA_0LG0LE_---0LF_0LC0RC_0RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
