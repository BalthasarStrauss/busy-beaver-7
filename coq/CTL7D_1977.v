(* CTL7D_1977.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1977) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_00 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_01 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1977_02 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0LF_0LE---_0LF1LC_1RA0LE_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0RF_0RE---_0RF1RC_1LA0RE_1RA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_03 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RF_0LE0LD_1LA0LC_1RB0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0LF_0RE0RD_1RA0RC_1LB0RA_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_04 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RF_0LE0LD_1LA0LC_1RB0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0LF_0RE0RD_1RA0RC_1LB0RF_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_05 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1RB_0LE0LD_1RA0LF_1LD0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1LB_0RE0RD_1LA0RF_1RD0LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_06 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1RB_0LE0LD_1RA0LF_1LD0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1LB_0RE0RD_1LA0RF_1RD0LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_07 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1RB_0LE0LD_1RA0LF_1LD0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1LB_0RE0RD_1LA0RF_1RD0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_08 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1RB_0LE0LD_1RA0LF_1LD0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1LB_0RE0RD_1LA0RF_1RD0LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_09 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0RA_1LE---_1LF1LE_0LG0LC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0LA_1RE---_1RF1RE_0RG0RC_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_10 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0RA_1LE0LB_1RB0LF_1LE0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0LA_1RE0RB_1LB0RF_1RE0RE_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_11 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0RB_1RE0RD_1RF0RC_0LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD0LB_1LE0LD_1LF0LC_0RA0RF_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_12 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD1RB_1RE0RD_1RF0RC_1LA0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD1LB_1LE0LD_1LF0LC_1RA0RF_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_13 : ~halts (TM_from_str "1RB1RG_0RC1RB_0RD0LF_1RE1RA_1LC0RF_1LE0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_0LD0RF_1LE1LA_1RC0LF_1RE0RF_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_14 : ~halts (TM_from_str "1RB1RG_0RC1RB_0RD0LF_1RE1RA_1LC0RF_1LE0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_0LD0RF_1LE1LA_1RC0LF_1RE0RF_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_15 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0LC_0LE0LC_1RA0LF_1RA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0RC_0RE0RC_1LA0RF_1LA1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_16 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0LC_1LE1RC_1RA0LF_1LC0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0RC_1RE1LC_1LA0RF_1RC0RB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_17 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE0LC_1LF1LD_1LA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_0RE0RC_1RF1RD_1RA0RD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_18 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE0LC_1LF1LD_1LA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_0RE0RC_1RF1RD_1RA0RD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_19 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0LF_1RB0LE_1RA0LD_1RB0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD0RF_1LB0RE_1LA0RD_1LB0LE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_20 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0LF_1RB0LE_1RA0LD_1RB0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD0RF_1LB0RE_1LA0RD_1LB0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_21 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0LF_1RB0LE_1RA0LD_1RG0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD0RF_1LB0RE_1LA0RD_1LG0LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_22 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0LF_1RE0LE_1RB1LC_1RA0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD0RF_1LE0RE_1LB1RC_1LA0LF_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_23 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0RA_1LE0LB_0LF0LD_0RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD0LA_1RE0RB_0RF0RD_0LG---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1977_24 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0RF_1LE1RD_1RA0LE_1LA1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD0LF_1RE1LD_1LA0RE_1RA1LE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
