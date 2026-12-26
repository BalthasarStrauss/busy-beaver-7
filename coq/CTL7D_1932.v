(* CTL7D_1932.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1932) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_00 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD1RF_1LD1RA_1RC0LA_0RE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD1LF_1RD1LA_1LC0RA_0LE1LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_01 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0RF_1LE1RA_0LF1LA_1RG0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_0LD0LF_1RE1LA_0RF1RA_1LG0LD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_02 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0LG_1LE1LD_1RF0LC_0RA0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD0RG_1RE1RD_1LF0RC_0LA0LG_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0RA1LA_1LA0LA_1LF0RG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0LA1RA_1RA0RA_1RF0LG_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1932_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RD_0RA0LA_0RB0LB_0LE0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LD_0LA0RA_0LB0RB_0RE0LG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RF_---0LA_1LA1LC_1LE0RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LF_---0RA_1RA1RC_1RE0LG_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LB_1LE1LE_1LA0LD_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RB_1RE1RE_1RA0RD_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_07 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0LA_0LE0LD_1RE0LF_1LA0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0RA_0RE0RD_1LE0RF_1RA0LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_09 : ~halts (TM_from_str "1RB0LF_0LB1RC_1LD0RF_1LF1LE_1LC0LA_0RA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1RD0LF_1RF1RE_1RC0RA_0LA1RG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_10 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD---_1LE0RG_0LF0LA_1RA0LA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD---_1RE0LG_0RF0RA_1LA0RA_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_11 : ~halts (TM_from_str "1RB0LF_0LC---_1RD1LD_1RE1LD_0RG1LA_1RE0LE_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1LD1RD_1LE1RD_0LG1RA_1LE0RE_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_12 : ~halts (TM_from_str "1RB0LF_0LC1RB_0LD1LC_1RE0LE_1RA1LG_1RE0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_0RD1RC_1LE0RE_1LA1RG_1LE0LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_13 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD0RA_1RE0RG_1LF0RB_1LA0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_1LD0LA_1LE0LG_1RF0LB_1RA0RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RC_0LE0LB_0LA1LF_1LA0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1LC_0RE0RB_0RA1RF_1RA0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_15 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RA_1LE1LD_1RC1LC_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LA_1RE1RD_1LC1RC_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_16 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE---_0LA1LE_1LE1LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE---_0RA1RE_1RE1RG_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_17 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RD_1RE0RD_0LA0RA_1LA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LD_1LE0LD_0RA0LA_1RA1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_18 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD0RA_1LE0LC_1LA1RF_1LG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_0LD0LA_1RE0RC_1RA1LF_1RG---_0RA0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_19 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0RE_1LB---_0LA1LE_0RG0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0LE_1RB---_0RA1RE_0LG0RG_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_20 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1RB_1LB1LG_1LA0LA_0RE0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD1LB_1RB1RG_1RA0RA_0LE0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_21 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_1LE---_1LG0RF_0RD1LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_1RE---_1RG0LF_0LD1RC_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_22 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RD_1LC0LE_1RB1LE_---0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LD_1RC0RE_1LB1RE_---0RG_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_23 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD1RD_0RE0RG_1LF---_1LA0LA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_0RD1LD_0LE0LG_1RF---_1RA0RA_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1932_24 : ~halts (TM_from_str "1RB0LF_0RC1RC_0RD1RA_1RE0RF_1LA0RA_1LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_0LD1LA_1LE0LF_1RA0LA_1RE1LG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
