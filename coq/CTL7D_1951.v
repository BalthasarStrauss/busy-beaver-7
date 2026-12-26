(* CTL7D_1951.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1951) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_00 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RA0LD_1LB1LD_0RE1RF_1RC1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1LA0RD_1RB1RD_0LE1LF_1LC1LE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_01 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RD0LC_1LA1RA_0LF1RD_1RF0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1LD0RC_1RA1LA_0RF1LD_1LF0LE_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_02 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RB1LD_1LA1LF_1RE0LD_1RG1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_0LB1RD_1RA1RF_1LE0RD_1LG1RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_03 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RD0LC_0LB1RE_1LA0RF_1LG0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_0LD0RC_0RB1LE_1RA0LF_1RG0LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_04 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LG1LD_1LE1LE_1RF0LC_---0RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0RG1RD_1RE1RE_1LF0RC_---0LA_1LE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_05 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RG0RD_1RE1RD_1RF0LA_1LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_1LG0LD_1LE1LD_1LF0RA_1RA0RF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA1LC_0RB1RB_0LC1LF_---0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA1RC_0LB1LB_0RC1RF_---0RG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1951_07 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RA1RD_0LA1LA_1RF0LD_0RC0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LA1LD_0RA1RA_1LF0RD_0LC0LE_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_08 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD1RF_1LB0RE_1LD1LA_0RG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD1LF_1RB0LE_1RD1RA_0LG0LC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_09 : ~halts (TM_from_str "1RB1LE_1RC0LB_1LD0RF_1RG0LA_0LA0LG_0RD---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1RD0LF_1LG0RA_0RA0RG_0LD---_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1951_10 : ~halts (TM_from_str "1RB1LE_1RC0LG_0RD0RB_1RE---_1RF1LA_1LA0RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0LD0LB_1LE---_1LF1RA_1RA0LA_1RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1LG_1LE0LB_0LF1LA_1RC0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1RG_1RE0RB_0RF1RA_1LC0RC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_12 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0LF_1LF1RA_0LF0LA_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0RF_1RF1LA_0RF0RA_1LG1LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_13 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RF_1RB0LA_0LA1LE_1RG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LF_1LB0RA_0RA1RE_1LG1RA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_14 : ~halts (TM_from_str "1RB1LE_1RC0RD_1RD1RF_0LA0LB_1RB0LA_1LA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1LD1LF_0RA0RB_1LB0RA_1RA1LG_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_15 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_16 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_17 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0LC_1LA1LB_1LC0LF_---1RE_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD0RC_1RA1RB_1RC0RF_---1LE_1LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_18 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RF_---0LA_0LB0LD_1LC0RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LF_---0RA_0RB0RD_1RC0LG_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_19 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LG_1LE1LD_0RF0LC_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RG_1RE1RD_0LF0RC_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_20 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LG_1LE1LD_1RF0LC_---1RG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RG_1RE1RD_1LF0RC_---1LG_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_21 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LG_1RA1LD_1RG1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RG_1LA1RD_1LG1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_22 : ~halts (TM_from_str "1RB1LE_1RC1RG_0RD0LF_1RE0RF_0LA0RC_1LE0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_0LD0RF_1LE0LF_0RA0LC_1RE0LA_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_23 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LE1RD_1RC---_1RA0RA_0LB1LA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_1RE1LD_1LC---_1LA0LA_0RB1RA_0LA1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1951_24 : ~halts (TM_from_str "1RB1LF_0LC1RB_1RE1RD_0RB1LE_1LD1LF_0LA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LB_1LE1LD_0LB1RE_1RD1RF_0RA0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
