(* CTL7D_1937.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1937) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1937_00 : ~halts (TM_from_str "1RB0RB_1RC0LB_1LD1RE_0RB1LB_---1RF_1LC0RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1RD1LE_0LB1RB_---1LF_1RC0LG_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_01 : ~halts (TM_from_str "1RB0RB_1RC0LB_1RD0RB_1LE1RG_1LF0LE_0LG1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1LD0LB_1RE1LG_1RF0RE_0RG1RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_02 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD1LF_---0LE_0LA1LA_0LG0LF_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1RD1RF_---0RE_0RA1RA_0RG0RF_1LG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_03 : ~halts (TM_from_str "1RB0RB_1RC0RF_1RD0RE_1LE0LD_1RA0LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LF_1LD0LE_1RE0RD_1LA0RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_04 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD0LF_1LE1RD_0LG0LF_0RE0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_1RD0RF_1RE1LD_0RG0RF_0LE0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_05 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_1RB1RF_---1LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_1RE0RD_1LB1LF_---1RG_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_06 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RG_1LF1LE_1RB1LD_1RA0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LG_1RF1RE_1LB1RD_1LA0RD_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_07 : ~halts (TM_from_str "1RB0RC_0LA0LF_0LD---_1RE0LE_1LF0LD_1RG1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RF_0RD---_1LE0RE_1RF0RD_1LG1LF_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_08 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG1RE_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG1LE_1LG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_09 : ~halts (TM_from_str "1RB0RC_0LC---_1LF1RD_1RE1LF_1RF1RA_0LG1LD_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RF1LD_1LE1RF_1LF1LA_0RG1RD_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_10 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LD1LC_1RA0LD_0LF1RF_1RG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_0RD1RC_1LA0RD_0RF1LF_1LG1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_11 : ~halts (TM_from_str "1RB0RC_0LC1LF_1RD0LD_1RE0LG_1LB0LA_1LA1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RF_1LD0RD_1LE0RG_1RB0RA_1RA1RB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1937_12 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RA1LD_0LE1LC_1LA1RB_1RG0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LA1RD_0RE1RC_1RA1LB_1LG0RG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_13 : ~halts (TM_from_str "1RB0RC_0RC1LB_1LD0RG_1LE---_0LF1LF_0LG0LD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RB_1RD0LG_1RE---_0RF1RF_0RG0RD_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_14 : ~halts (TM_from_str "1RB0RC_0RC1RA_1RD---_1LE1RG_1RG0LF_1LE0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LA_1LD---_1RE1LG_1LG0RF_1RE0RE_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_15 : ~halts (TM_from_str "1RB0RC_1LA---_0RE1LD_1RA0LG_1LF1LD_1LG1LB_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0LE1RD_1LA0RG_1RF1RD_1RG1RB_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_16 : ~halts (TM_from_str "1RB0RC_1LA0RA_0LC1RD_1LE0LB_1LG0LF_1LD---_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_0RC1LD_1RE0RB_1RG0RF_1RD---_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_17 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1LC_1LA0LB_0LC1RF_---0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1RC_1RA0RB_0RC1LF_---0LG_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_18 : ~halts (TM_from_str "1RB0RC_1LC---_1LE0LD_1LC1LA_0RF1RE_1LG1RF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RE0RD_1RC1RA_0LF1LE_1RG1LF_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_19 : ~halts (TM_from_str "1RB0RC_1LC---_1LE1RD_1RF0LE_0LA1LD_1RG1RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RE1LD_1LF0RE_0RA1RD_1LG1LG_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_20 : ~halts (TM_from_str "1RB0RC_1LC---_1RA1RD_1LD1LE_0LD1LF_1RG0LF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LA1LD_1RD1RE_0RD1RF_1LG0RF_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_21 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RE1LD_0LB1LF_1RG1LF_0LG0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1LE1RD_0RB1RF_1LG1RF_0RG0RC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_22 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RA1LD_1RA1LE_1LC1LF_---0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LA1RD_1LA1RE_1RC1RF_---0RG_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_23 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RD0LB_1RE0RE_1RA1LF_---1RG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LD0RB_1LE0LE_1LA1RF_---1LG_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1937_24 : ~halts (TM_from_str "1RB0RC_1LC0LD_0LD1LC_0RE0LC_1RF---_0RE0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_0RD1RC_0LE0RC_1LF---_0LE0LG_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
