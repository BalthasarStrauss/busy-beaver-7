(* CTL7D_6325.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6325) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_00 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RD1LB_0RA1RE_1RG0LF_0RG0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LD1RB_0LA1LE_1LG0RF_0LG0RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6325_01 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RD_0LD1RE_1RF---_0RB0RF_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LD_0RD1LE_1LF---_0LB0LF_1RG0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_02 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD0RF_0LE1RF_1LA0LC_1RG---_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0LD0LF_0RE1LF_1RA0RC_1LG---_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LC1LD_1LF0RB_---0RB_1RA1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RC1RD_1RF0LB_---0LB_1LA1RG_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6325_04 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1LG_1LA1RF_0LE1RC_0LB0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD1RG_1RA1LF_0RE1LC_0RB0LG_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_05 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_0LA1LF_0RB0LG_0RA0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RB1LC_0RA1RF_0LB0RG_0LA0RB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LG0RB_1LA0RB_0LF---_1RG1LE_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RG0LB_1RA0LB_0RF---_1LG1RE_0LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_1RA0RE_---1RD_0LG1LF_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LD0RC_1LA0LE_---1LD_0RG1RF_0LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_08 : ~halts (TM_from_str "1RB0LF_0RC---_1LC0RD_1RA1LE_0LA1LD_1LD0LG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RC0LD_1LA1RE_0RA1RD_1RD0RG_0LG0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_09 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD1RA_1LE---_1LE0LA_0LG1RE_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_0LD1LA_1RE---_1RE0RA_0RG1LE_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA1LE_1RB0RE_0LC1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA1RE_1LB0LE_0RC1RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6325_11 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD0RD_0LE0LC_0RF0LB_1RG---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1RD0LD_0RE0RC_0LF0RB_1LG---_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_12 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD1RD_0RB0LE_1LA1LF_0LG---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1RD1LD_0LB0RE_1RA1RF_0RG---_0RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_13 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD1RD_1LE0RB_1LF1LA_0LE1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD1LD_1RE0LB_1RF1RA_0RE1LC_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LF1LD_1LA1LC_1LF0RB_---0LA_0RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0RF1RD_1RA1RC_1RF0LB_---0RA_0LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_15 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0RC_0LE1RF_1LC1LF_1LA1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_1LD0LC_0RE1LF_1RC1RF_1RA1RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_16 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD1RE_0LF1LE_1LA0RC_0RF1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD1LE_0RF1RE_1RA0LC_0LF1LC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6325_17 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0RB_1LE1LB_1LB0LF_1LG0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LA_0RD0LB_1RE1RB_1RB0RF_1RG0RF_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_18 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LF1LD_1RB---_0RB0RE_1LG1LA_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0RF1RD_1LB---_0LB0LE_1RG1RA_0RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_0LE0LG_1LF1LA_0RB0LC_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_0RE0RG_1RF1RA_0LB0RC_1RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1LE1LG_1LF0LC_1RA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RF0RD_1RE1RG_1RF0RC_1LA1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_21 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE0LG_1LF---_0LC0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE0RG_1RF---_0RC0RG_1RF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_22 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0RE_0LF0LA_1LF0RC_1LG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_1RD0LE_0RF0RA_1RF0LC_1RG1LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_23 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0RB_0LE1LA_0LD1LF_0LG---_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD0LB_0RE1RA_0RD1RF_0RG---_0LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6325_24 : ~halts (TM_from_str "1RB0RB_1LC0RB_1LD1RA_0LC0LE_1RF0LF_0RA0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LB_1RD1LA_0RC0RE_1LF0RF_0LA0RG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
