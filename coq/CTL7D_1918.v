(* CTL7D_1918.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1918) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_00 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD0LC_1LA1LE_0LC1LA_0RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD0RC_1RA1RE_0RC1RA_0LG0LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_01 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD0LC_1LA1LE_0LC1RF_0RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD0RC_1RA1RE_0RC1LF_0LG0LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_02 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD0RG_1RA0LE_0LF0LC_0RD0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD0LG_1LA0RE_0RF0RC_0LD0RB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_03 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD1LE_1RA0LC_0RA0LD_1RD0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD1RE_1LA0RC_0LA0RD_1LD0LG_---0LC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_04 : ~halts (TM_from_str "1RB1RF_1RC1LF_1RD0RG_0RE1LE_1LA0RA_1LB0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1LD0LG_0LE1RE_1RA0LA_1RB0RB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_05 : ~halts (TM_from_str "1RB1RF_1RC1LF_1RD0RG_1LE0RA_---0LB_0RE1LB_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1LD0LG_1RE0LA_---0RB_0LE1RB_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_06 : ~halts (TM_from_str "1RB1RF_1RC1LG_0RD---_0LE1RE_1RF1RG_1LB1RD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_0LD---_0RE1LE_1LF1LG_1RB1LD_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_07 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD---_1LE0LD_1LF1RG_1RF0RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1RD---_1RE0RD_1RF1LG_1LF0LA_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_08 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD0RC_0LF1LE_1LA0LA_0RB0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1RD0LC_0RF1RE_1RA0RA_0LB0RD_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_09 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD1LC_0RA1LE_0RC0LE_0RB1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1RD1RC_0LA1RE_0LC0RE_0LB1LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1918_10 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD1RE_1RF1LC_---0LD_0RA0RG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1RD1LE_1LF1RC_---0RD_0LA0LG_1RD0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_11 : ~halts (TM_from_str "1RB1RF_1RC1LG_1RD---_1LE1RA_1RG1LA_1LF0LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1LD---_1RE1LA_1LG1RA_1RF0RG_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_12 : ~halts (TM_from_str "1RB1RF_1RC1LG_1RD1RA_1LE1LF_1RB0LD_0LE1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1LD1LA_1RE1RF_1LB0RD_0RE1LG_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_13 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0LE_0RA0LE_1LC1LD_0RG---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0RE_0LA0RE_1RC1RD_0LG---_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_14 : ~halts (TM_from_str "1RB1RF_1RC1RA_0RD0RA_1LD0RE_---0LF_1LG1LE_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_0LD0LA_1RD0LE_---0RF_1RG1RE_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_15 : ~halts (TM_from_str "1RB1RF_1RC1RA_0RD0RA_1LE---_1LC0LF_1LG1LE_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_0LD0LA_1RE---_1RC0RF_1RG1RE_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_16 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LE_1RB1LC_0LF0LD_0RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0RE_1LB1RC_0RF0RD_0LG0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_17 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LG_1LE0LD_1LA1LC_1LA0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0RG_1RE0RD_1RA1RC_1RA0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_18 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RA_1RC1LE_1LA1LD_0LE0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0LA_1LC1RE_1RA1RD_0RE0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_19 : ~halts (TM_from_str "1RB1RF_1RC1RA_1RD0LF_0RE1RE_1LC1RA_1RG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1LD0RF_0LE1LE_1RC1LA_1LG0RC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1918_20 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0LD_1RE1LC_0RE1RA_1RA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0RD_1LE1RC_0LE1LA_1LA0LG_---1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_21 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RD_1RA0LE_0RC0LD_0RG---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0LD_1LA0RE_0LC0RD_0LG---_0RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_22 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RD_1RA0LE_0RF0LD_0RG---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0LD_1LA0RE_0LF0RD_0LG---_0RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_23 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD1LG_0RA0LE_0LC0LE_0RD---_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD1RG_0LA0RE_0RC0RE_0LD---_0RB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1918_24 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD1LG_1LE0LD_1RA0LD_0RE1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD1RG_1RE0RD_1LA0RD_0LE1LB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
