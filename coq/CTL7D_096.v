(* CTL7D_096.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 96) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1LD1RF_1LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1RD1LF_1RG1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RA1RF_1LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LA1LF_1RG1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_04 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_07 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_08 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_09 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_10 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1LD_1RE0LB_0LD1RF_---1RA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1RD_1LE0RB_0RD1LF_---1LA_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_11 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1LD_1RE0LB_0LF1RF_---1RA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1RD_1LE0RB_0RF1LF_---1LA_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_12 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1LD_1RE0LB_0LG1RF_---1RA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1RD_1LE0RB_0RG1LF_---1LA_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_13 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1LD_1RE0LB_0RB1RF_---1RA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1RD_1LE0RB_0LB1LF_---1LA_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_14 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1LD_1RE0LB_1LC1RF_---1RA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1RD_1LE0RB_1RC1LF_---1LA_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_15 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1LD_1RE0LB_1LC1RF_---1RA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1RD_1LE0RB_1RC1LF_---1LA_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_16 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1LD_1RE0LB_1LD1RF_---1RA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1RD_1LE0RB_1RD1LF_---1LA_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_17 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1LD_1RE0LB_1RA1RF_---1RA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1RD_1LE0RB_1LA1LF_---1LA_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_18 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1LD_1RE0LB_1RG0RF_---1LE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1RD_1LE0RB_1LG0LF_---1RE_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_096_19 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LE0LD_0LE1RF_1RA0LC_0RA---_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RE0RD_0RE1LF_1LA0RC_0LA---_0RF1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_20 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RF0LD_1RE0LF_1RC---_1RA1LF_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1LF0RD_1LE0RF_1LC---_1LA1RF_0RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_21 : ~halts (TM_from_str "1RB0RD_1LC1LC_1LD0LB_1RE0LC_1RA1RF_0RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1RD0RB_1LE0RC_1LA1LF_0LD1LG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_22 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LD0LC_1RA0LB_1LB0LF_0LE1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1RD0RC_1LA0RB_1RB0RF_0RE1RG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_23 : ~halts (TM_from_str "1RB0RD_1LC1LF_---0LD_1RE0LB_1RA1RE_1LD0LG_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_---0RD_1LE0RB_1LA1LE_1RD0RG_1RD1RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_096_24 : ~halts (TM_from_str "1RB0RD_1LC1LF_---0LD_1RE0LB_1RA1RE_1LD0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_---0RD_1LE0RB_1LA1LE_1RD0RG_1LA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
