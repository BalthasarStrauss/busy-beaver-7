(* CTL7D_681.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 681) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_00 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RA_0LA0LG_1LD1RF_1RE0LD_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LA_0RA0RG_1RD1LF_1LE0RD_1RD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_01 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RA_1LE1LD_0LF0LE_1RG1LD_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LA_1RE1RD_0RF0RE_1LG1RD_1LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_02 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RE_1LA0RA_1LC0LF_1LE0LG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LE_1RA0LA_1RC0RF_1RE0RG_0RE0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_03 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD0LD_0LE1LC_1RA0LF_0LA1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1RD0RD_0RE1RC_1LA0RF_0RA1RG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_681_04 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD0RA_1LB0LD_1RF1RG_1RA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1RD0LA_1RB0RD_1LF1LG_1LA0RF_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_05 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD0RF_0LB0LA_1LD1RG_0RE0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1RD0LF_0RB0RA_1RD1LG_0LE0LD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_06 : ~halts (TM_from_str "1RB0RE_1RC0LA_1RD0RB_1LE0RG_1LF0LF_1RC0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1LD0LB_1RE0LG_1RF0RF_1LC0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_07 : ~halts (TM_from_str "1RB0RE_1RC0LB_0LD0RC_1RA1LD_1RG0RF_1LF1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0RD0LC_1LA1RD_1LG0LF_1RF1LB_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_08 : ~halts (TM_from_str "1RB0RE_1RC0LB_0LD0RF_1LE1LD_0RF1RB_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0RD0LF_1RE1RD_0LF1LB_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_09 : ~halts (TM_from_str "1RB0RE_1RC0LB_0LD0RG_0LE1LD_1RF0LB_1LC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0RD0LG_0RE1RD_1LF0RB_1RC---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_10 : ~halts (TM_from_str "1RB0RE_1RC0LB_0LD0RG_1LE1LD_0RF1RB_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0RD0LG_1RE1RD_0LF1LB_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_11 : ~halts (TM_from_str "1RB0RE_1RC0LB_0LD0RG_1LE1LD_1RF1RB_---1LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0RD0LG_1RE1RD_1LF1LB_---1RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_12 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0LC_1RA1LB_1RF1LF_0RG---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0RC_1LA1RB_1LF1RF_0LG---_1LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_13 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0LC_1RA1LB_1RF1RA_0RG---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0RC_1LA1RB_1LF1LA_0LG---_1LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_14 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0RD_1RG0LA_1LF---_1RB0RA_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0LD_1LG0RA_1RF---_1LB0LA_0LF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_15 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0RF_0LB0LA_0LC---_0RD1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0LF_0RB0RA_0RC---_0LD1LG_1LF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_16 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0RG_1RA0LE_1RD0LF_0LB0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0LG_1LA0RE_1LD0RF_0RB0LF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_17 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0RG_1RB0LE_1RF1LD_1RA1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0LG_1LB0RE_1LF1RD_1LA1RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_18 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1LA_1RE0LC_1LC1RF_1RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1RA_1LE0RC_1RC1LF_1LA0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_19 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1RG_0RF0LE_1LC1LA_---0RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1LG_0LF0RE_1RC1RA_---0LG_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_20 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD1LB_1RE1LC_1RF---_0RG0LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_0RD1RB_1LE1RC_1LF---_0LG0RC_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_21 : ~halts (TM_from_str "1RB0RE_1RC0LC_0LD1RA_1LB1LC_1RD1RF_0RG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_0RD1LA_1RB1RC_1LD1LF_0LG0RB_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_22 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RF_---0LE_1LG1LF_1RA0LB_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0LF_---0RE_1RG1RF_1LA0RB_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_681_23 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD1RF_1LE0RA_0LG0LD_0RD---_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_1LD1LF_1RE0LA_0RG0RD_0LD---_1RB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_681_24 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB1RG_0RF1LE_1LD0LE_0RA1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_0RB1LG_0LF1RE_1RD0RE_0LA1LF_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
