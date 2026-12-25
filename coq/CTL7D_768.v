(* CTL7D_768.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 768) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_00 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1LD_1LC0LF_1RA0LF_1LE0LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LE1RD_1RC0RF_1LA0RF_1RE0RE_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_01 : ~halts (TM_from_str "1RB0RG_1LC---_1RE1LD_1LE1RE_0RF0LE_1LB1RA_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LE1RD_1RE1LE_0LF0RE_1RB1LA_0LD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_02 : ~halts (TM_from_str "1RB0RG_1LC0LA_---0LD_1RE0LE_1RF1LC_1LB0LG_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_---0RD_1LE0RE_1LF1RC_1RB0RG_0RE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_03 : ~halts (TM_from_str "1RB0RG_1LC0LA_---0LD_1RE0LE_1RF1LC_1LB1LA_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_---0RD_1LE0RE_1LF1RC_1RB1RA_0RE1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_04 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LA1LD_1RE0LF_0RA0RD_1LD0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_0RA1RD_1LE0RF_0LA0LD_1RD0RB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_05 : ~halts (TM_from_str "1RB0RG_1LC0LA_0RE0LD_0LC1LF_1RE0RA_0LC0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_0LE0RD_0RC1RF_1LE0LA_0RC0LC_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_06 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RE1LD_1LB1LC_1RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_1LE1RD_1RB1RC_1LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_07 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RF0LD_1LE0RC_1LB1LD_1LA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_1LF0RD_1RE0LC_1RB1RD_1RA1LF_---1LD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_768_08 : ~halts (TM_from_str "1RB0RG_1LC0LB_0LF0RD_1RA1LE_0LB---_0RD0LD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_0RF0LD_1LA1RE_0RB---_0LD0RD_0LC1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_09 : ~halts (TM_from_str "1RB0RG_1LC0LB_0RE0LD_0LC0LA_0RF1RE_1RA1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_0LE0RD_0RC0RA_0LF1LE_1LA1RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_10 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LD1LA_1RE0LG_---0RF_1LA1RF_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1RD1RA_1LE0RG_---0LF_1RA1LF_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_11 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LE1LD_0LB---_1RF0LC_0RA0RE_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1RE1RD_0RB---_1LF0RC_0LA0LE_0LF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_12 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD0LB_1LE1RE_1RF0LA_1RE0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1LD0RB_1RE1LE_1LF0RA_1LE0LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_13 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RD0LB_1RE0RC_0RA1LF_1RE0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1LD0RB_1LE0LC_0LA1RF_1LE0RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_14 : ~halts (TM_from_str "1RB0RG_1LC0LC_0LA1RD_0RF1LE_---1LA_1LC1RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_0RA1LD_0LF1RE_---1RA_1RC1LD_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_15 : ~halts (TM_from_str "1RB0RG_1LC0LC_0RG0RD_1RE1LE_0LF---_0LB0RB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_0LG0LD_1LE1RE_0RF---_0RB0LB_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_16 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD0LB_0RF0RE_1RD1RG_1LB---_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD0RB_0LF0LE_1LD1LG_1RB---_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_17 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1LB_0LC1RE_---1RF_0RE1RA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1RB_0RC1LE_---1LF_0LE1LA_1RD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_18 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1LB_0RB0RE_---1RF_0LC0RA_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1RB_0LB0LE_---1LF_0RC0LA_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_19 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1LB_1RE0LB_1RF1RD_1RA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1RB_1LE0RB_1LF1LD_1LA0RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_20 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1RC_1LE0RA_1RB0LF_0RG0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1LC_1RE0LA_1LB0RF_0LG0RE_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_21 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1RC_1LE0RA_1RB0LF_1LC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1LC_1RE0LA_1LB0RF_1RC0RE_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_22 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1RC_1LE0RA_1RG0LF_1LC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1LC_1RE0LA_1LG0RF_1RC0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_23 : ~halts (TM_from_str "1RB0RG_1LC0LD_---0LD_1LE1LF_1LF0RB_1RA1LB_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_---0RD_1RE1RF_1RF0LB_1LA1RB_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_768_24 : ~halts (TM_from_str "1RB0RG_1LC0LD_---0LD_1RE0LE_1RF1LB_0LA0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_---0RD_1LE0RE_1LF1RB_0RA0RG_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
