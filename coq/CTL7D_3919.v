(* CTL7D_3919.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3919) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_00 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LF_1RE1RG_1LB0LB_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RF_1LE1LG_1RB0RB_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_01 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD1RA_0LD1LB_1RD1RF_0RG---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD1LA_0RD1RB_1LD1LF_0LG---_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_02 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1LE_---0LC_1LF0LG_0LA0LE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1RE_---0RC_1RF0RG_0RA0RE_1RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_03 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LF_0RE0LB_1RF1RG_1LC0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD0RF_0LE0RB_1LF1LG_1RC0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_04 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD0RD_1RA1LB_1LA0LB_0RG1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD0LD_1LA1RB_1RA0RB_0LG1RE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_05 : ~halts (TM_from_str "1RB0RG_0LC0RC_0LE1RD_1LE0LE_1RF0LD_1RA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_0RE1LD_1RE0RE_1LF0RD_1LA0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_06 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1RB_1RE0LC_1LF0LA_0LA0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1LB_1LE0RC_1RF0RA_0RA0RG_0RE0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_07 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LA_0LE1LD_0LG0LF_0LD1RD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0RA_0RE1RD_0RG0RF_0RD1LD_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_08 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RF_1RE1LA_1LG0LC_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LF_1LE1RA_1RG0RC_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_09 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1LE_1LB0LF_1LF---_1LG0RF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD1RE_1RB0RF_1RF---_1RG0LF_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_10 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0LD_1LE0RC_0RF1LC_---1RA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD0RD_1RE0LC_0LF1RC_---1LA_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_11 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD0RE_1LE0LG_0RF1LD_---1RA_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD0LE_1RE0RG_0LF1RD_---1LA_1RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_12 : ~halts (TM_from_str "1RB0RG_1LC---_1RD0LC_1LE0RE_1RA1LF_0LG0LA_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LD0RC_1RE0LE_1LA1RF_0RG0RA_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_13 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1RC_1LE0RA_1RF0LF_1LC0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1LC_1RE0LA_1LF0RF_1RC0RE_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3919_14 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RA1LD_1RE1LB_---0RF_0LD1RA_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LA1RD_1LE1RB_---0LF_0RD1LA_1RA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_15 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LC_0LE0LG_1RE1LF_---0LB_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0RC_0RE0RG_1LE1RF_---0RB_1LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_16 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_0LC1RF_1RB---_0RG0RE_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_0RC1LF_1LB---_0LG0LE_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_17 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD0LC_1RE0LF_0RF1RC_1RA0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RD0RC_1LE0RF_0LF1LC_1LA0RD_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_18 : ~halts (TM_from_str "1RB0RG_1LC0RB_0RE0LD_0LC0LF_0RA1RF_1RE0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0LE0RD_0RC0RF_0LA1LF_1LE0RE_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3919_19 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE0LD_0RE0LC_1LC1RF_1RA0LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LE0RD_0LE0RC_1RC1LF_1LA0RB_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_20 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RD0LD_1LA1LF_1LE1RD_0LA0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0LD0RD_1RA1RF_1RE1LD_0RA0RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_21 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA0LD_1LC1LA_1RF0RA_1LC0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RA0RD_1RC1RA_1LF0LA_1RC0LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_22 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LC_1RA0RC_0LC0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_1RC0RC_1LA0LC_0RC0RG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_23 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RF1LD_0RE0LE_0LC0LD_1RA1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LF1RD_0LE0RE_0RC0RD_1LA1LD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3919_24 : ~halts (TM_from_str "1RB0RG_1LC1LA_---1RD_1LE1LD_0RF0LB_1LA1RF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_---1LD_1RE1RD_0LF0RB_1RA1LF_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
