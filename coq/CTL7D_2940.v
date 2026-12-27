(* CTL7D_2940.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2940) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LA_1RA0RB_1RD0RF_0RG1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1LD0RA_1LA0LB_1LD0LF_0LG1RF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_01 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1LF1RA_1RF0LF_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1RF1LA_1LF0RF_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_02 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LF1LA_1LG0RE_0RB1RA_1RB0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RF1RA_1RG0LE_0LB1LA_1LB0RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2940_03 : ~halts (TM_from_str "1RB1LC_1LC0RG_1LF0LD_1LE0RC_0LC---_1RB0LB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_1RF0RD_1RE0LC_0RC---_1LB0RB_1RC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_04 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LG1LD_0RB1LE_---0LF_1RD0LD_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RG1RD_0LB1RE_---0RF_1LD0RD_0RF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_05 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RF1LA_1LE0LB_---0LD_1LD0RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1LF1RA_1RE0RB_---0RD_1RD0LG_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_06 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0RF_1LE0LA_0LE1LD_0RB1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_0LD0LF_1RE0RA_0RE1RD_0LB1LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_07 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0LF_---1RE_1LF1RE_0LG1LA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0RF_---1LE_1RF1LE_0RG1RA_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_08 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RA_1LF0LC_1LC0LG_1RB1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0LA_1RF0RC_1RC0RG_1LB1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_09 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_1LA0LE_0LG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_1RA0RE_0RG0RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_10 : ~halts (TM_from_str "1RB1LD_0LC0RD_1RD1LC_1RG1RE_1RB1LF_1RD0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_1LD1RC_1LG1LE_1LB1RF_1LD0RA_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_11 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LD1LD_1LA0LC_0RG1LF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1RD1RD_1RA0RC_0LG1RF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_12 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LA_1LA0LA_0RC1RF_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0RA_1RA0RA_0LC1LF_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_13 : ~halts (TM_from_str "1RB1LD_0RC1RE_0LD---_1LA0LG_0RF1RB_1RG0RD_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_0RD---_1RA0RG_0LF1LB_1LG0LD_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_14 : ~halts (TM_from_str "1RB1LD_1LC0LB_---0RA_1LE0LD_0LF0LE_1RG1RA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_---0LA_1RE0RD_0RF0RE_1LG1LA_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_15 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA0LC_0RE0LG_0LF1RE_1RA0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA0RC_0LE0RG_0RF1LE_1LA0LF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2940_16 : ~halts (TM_from_str "1RB1LD_1LC0RE_---0LD_1RA1LF_0LB0RG_1LA1LB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_---0RD_1LA1RF_0RB0LG_1RA1RB_1LA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_17 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RG1RD_1LA0LA_0RC1LF_0RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0LG1LD_1RA0RA_0LC1RF_0LB1LF_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_18 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LG0RA_1RE0LE_0RB1LF_---0LD_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RG0LA_1LE0RE_0LB1RF_---0RD_1LE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_19 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LA0LD_0LE0LG_1LF1LE_0RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RA0RD_0RE0RG_1RF1RE_0LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_20 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LD0LC_0LE0LF_1RE0RF_1RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1RD0RC_0RE0RF_1LE0LF_1LA0RD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2940_21 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LE0RA_0LC0LF_1LF---_1RB1LA_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1RE0LA_0RC0RF_1RF---_1LB1RA_1RF1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_22 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RD1LC_1LE0RE_1RF0LC_---0RG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1LD1RC_1RE0LE_1LF0RC_---0LG_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2940_23 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RE_0LG1LE_1RF0LA_1LC1RF_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LE_0RG1RE_1LF0RA_1RC1LF_1RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2940_24 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0LA_0LG0LC_1RE1RF_1LB0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0RA_0RG0RC_1LE1LF_1RB0LB_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
