(* CTL7D_1948.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1948) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_00 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_1RB0RE_1RF1RB_---1RG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_1LB0LE_1LF1LB_---1LG_1RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RE_0LB0LG_0LF0RB_0LD1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LE_0RB0RG_0RF0LB_0RD1LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_02 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0LF_---1RB_1LB1RG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_1LE0RF_---1LB_1RB1LG_1LB0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_03 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0LF_---1RB_1RG0LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_1LE0RF_---1LB_1LG0RB_1LB0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_04 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD0LB_0RF0RE_1RD1RG_1LB---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD0RB_0LF0LE_1LD1LG_1RB---_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_05 : ~halts (TM_from_str "1RB1LC_1LC0LF_0RG1RD_0RG1RE_1LB1RC_1LB1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_0LG1LD_0LG1LE_1RB1LC_1RB1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_06 : ~halts (TM_from_str "1RB1LC_1LC0RG_---1RD_1LG0RE_1LF1RB_1RC0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_---1LD_1RG0LE_1RF1LB_1LC0RG_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_07 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LF0RD_1RB1RE_0LE0RC_0LG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RF0LD_1LB1LE_0RE0LC_0RG---_1RA0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_08 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA0LD_0LE0LC_1RA0LG_0RA1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA0RD_0RE0RC_1LA0RG_0LA1LB_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_09 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_0LC0LD_1RF1LA_1LG1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0RE_0RC0RD_1LF1RA_1RG1LF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_10 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0RB_0LE1LB_1RF0LG_---0RC_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1RD0LB_0RE1RB_1LF0RG_---0LC_1RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1948_11 : ~halts (TM_from_str "1RB1LC_1RC1RA_0LD0RE_---1LE_1RB1LF_0LA0LG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_0RD0LE_---1RE_1LB1RF_0RA0RG_0RD0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_12 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD0RA_1LE0LC_0LF1RA_1RB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD0LA_1RE0RC_0RF1LA_1LB0RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_13 : ~halts (TM_from_str "1RB1LD_0LB0RC_1RD0RE_1LA0LG_0RA0LF_1RA---_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB0LC_1LD0LE_1RA0RG_0LA0RF_1LA---_1RD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_14 : ~halts (TM_from_str "1RB1LD_0LC0RA_1LE1RD_1RE1RG_1LF1LD_1RB0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LA_1RE1LD_1LE1LG_1RF1RD_1LB0RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_15 : ~halts (TM_from_str "1RB1LD_0LC0RF_---1LD_0LE1LE_1LA0RG_1LA1RF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---1RD_0RE1RE_1RA0LG_1RA1LF_0RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1948_16 : ~halts (TM_from_str "1RB1LD_0LC0RG_---1LD_1LE0LB_1RF1LA_1RD0RG_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_---1RD_1RE0RB_1LF1RA_1LD0LG_0RE1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_17 : ~halts (TM_from_str "1RB1LD_0LC1LF_1RF1RD_1RE0LG_1RC0RA_0LA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RF_1LF1LD_1LE0RG_1LC0LA_0RA0RB_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_18 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LD1LD_1LA0LA_0RG1RF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1RD1RD_1RA0RA_0LG1LF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_19 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RA_1RE0LD_1RF0RD_0LG0RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD1LA_1LE0RD_1LF0LD_0RG0LC_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_20 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA0RF_1LE1LA_1LB1RD_1RG1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA0LF_1RE1RA_1RB1LD_1LG1LC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_21 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD---_1LA0LG_0RF1RB_1RG0RD_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD---_1RA0RG_0LF1LB_1LG0LD_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_22 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD0RD_1LE1LE_0LF0LE_0RA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1LD0LD_1RE1RE_0RF0RE_0LA0RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_23 : ~halts (TM_from_str "1RB1LD_1LC---_0LD1LC_1RC0LE_1LF0LD_1RG1RA_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_0RD1RC_1LC0RE_1RF0RD_1LG1LA_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1948_24 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RA0LB_1RE0RD_1RC0RF_1RD0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0LA0RB_1LE0LD_1LC0LF_1LD0LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
