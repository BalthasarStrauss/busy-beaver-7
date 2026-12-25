(* CTL7D_128.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 128) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_128_00 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LF1LD_1RE0RB_0RF1LA_0RG1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LD_0RF1RD_1LE0LB_0LF1RA_0LG1RD_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_01 : ~halts (TM_from_str "1RB1LC_0LC1RG_0RF1LD_1RE0RF_1LA0RD_0LE0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_0LF1RD_1LE0LF_1RA0LD_0RE0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_02 : ~halts (TM_from_str "1RB1LC_0LC1RG_0RF1LD_1RE0RF_1LA0RD_1LC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_0LF1RD_1LE0LF_1RA0LD_1RC0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_03 : ~halts (TM_from_str "1RB1LC_0LC1RG_0RF1LD_1RE0RF_1LA0RD_1LG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_0LF1RD_1LE0LF_1RA0LD_1RG0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_04 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RC1LD_1RE0RF_1LA0RD_0LE0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_1LC1RD_1LE0LF_1RA0LD_0RE0RE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_05 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RC1LD_1RE0RF_1LA0RD_1LG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_1LC1RD_1LE0LF_1RA0LD_1RG0RE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LA_1RE0RF_1LF1RD_1RA0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RA_1LE0LF_1RF1LD_1LA0RG_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_128_07 : ~halts (TM_from_str "1RB1LC_0RC0LF_1RD0RA_1RE0LD_1LB0RG_0LB1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RF_1LD0LA_1LE0RD_1RB0LG_0RB1RC_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_08 : ~halts (TM_from_str "1RB1LC_0RC0RA_1RD0RF_1RE0LD_1LE0LA_1RG1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LA_1LD0LF_1LE0RD_1RE0RA_1LG1RA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_09 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD1LE_0LA0RF_1RF0LB_---0RG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD1RE_0RA0LF_1LF0RB_---0LG_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_128_10 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0LG_1RE1LD_---1RF_1LC0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0RG_1LE1RD_---1LF_1RC0LD_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_11 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0RB_0LE---_0LG1LF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0LB_0RE---_0RG1RF_1RG1LF_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_12 : ~halts (TM_from_str "1RB1LC_0RC1LB_1RD1RF_1RE0LD_1LE0LA_0RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RB_1LD1LF_1LE0RD_1RE0RA_0LG0LA_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_13 : ~halts (TM_from_str "1RB1LC_0RC1LC_1RD1RF_1RE0LD_1LE0LA_0RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RC_1LD1LF_1LE0RD_1RE0RA_0LG0LA_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_14 : ~halts (TM_from_str "1RB1LC_0RC1LG_1RD0LE_1RE0LF_1LF1LB_0LB1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RG_1LD0RE_1LE0RF_1RF1RB_0RB1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_15 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD1LE_0LA0RF_1RF0LB_---0RG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD1RE_0RA0LF_1LF0RB_---0LG_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_16 : ~halts (TM_from_str "1RB1LC_0RC1RC_1RD0RD_1LA1LE_0LA0LF_---0LG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LC_1LD0LD_1RA1RE_0RA0RF_---0RG_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_17 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0RG_0LE1RF_1RD1LE_0RA0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0LG_0RE1LF_1LD1RE_0LA0LA_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_18 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD1RG_0LE0LA_0RF0LC_1RB---_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD1LG_0RE0RA_0LF0RC_1LB---_0LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_19 : ~halts (TM_from_str "1RB1LC_0RC1RF_1RD1LE_0LC0RA_0LA0LG_0RE0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1LD1RE_0RC0LA_0RA0RG_0LE0LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_20 : ~halts (TM_from_str "1RB1LC_0RC1RF_1RD1LE_1LC0RA_0LA0LG_0RE0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1LD1RE_1RC0LA_0RA0RG_0LE0LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_21 : ~halts (TM_from_str "1RB1LC_0RC1RF_1RD1LE_1RE0RA_0LA0LG_0RE0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1LD1RE_1LE0LA_0RA0RG_0LE0LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_22 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LE_0LA0LD_1LF---_1RB1LB_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RE_0RA0RD_1RF---_1LB1RB_0LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_23 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD1RF_1RE0LD_1LE0LA_0RE0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD1LF_1LE0RD_1RE0RA_0LE0LA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_128_24 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LA1RD_0RA1LE_1RF0LA_---1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RA1LD_0LA1RE_1LF0RA_---1LG_0LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
