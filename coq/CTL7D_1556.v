(* CTL7D_1556.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1556) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_00 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RA1LB_1RA1LE_0LB0LF_---1LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LA1RB_1LA1RE_0RB0RF_---1RG_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_01 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD0LC_1RE0RG_0RA1LF_0LB0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD0RC_1LE0LG_0LA1RF_0RB0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_02 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RF1LE_0RA1RE_---1RG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LF1RE_0LA1LE_---1LG_1RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_03 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RF1LE_0RA1RE_0LG1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LF1RE_0LA1LE_0RG1LF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_04 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RF1RE_0RA1LA_---1RG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LF1LE_0LA1RA_---1LG_1RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_05 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RG1RE_---0RF_0RC1RA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LG1LE_---0LF_0LC1LA_0RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_06 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RG1RE_---0RF_0RC1RA_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LG1LE_---0LF_0LC1LA_1LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_07 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RG1RE_---0RF_1LC1RA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LG1LE_---0LF_1RC1LA_0RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_08 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_1LC1RE_0RF1RA_---0RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_1RC1LE_0LF1LA_---0LG_0LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_09 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LC_0RE1LB_---1RF_0RA1RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RC_0LE1RB_---1LF_0LA1LG_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_10 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LD0LB_1RE0LG_0RA0RF_1RA---_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0RD0RB_1LE0RG_0LA0LF_1LA---_1LD1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_11 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LD0RA_1LE1LC_1RF0LC_1RG0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0RD0LA_1RE1RC_1LF0RC_1LG0RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_12 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA0LB_1LE0RF_1RA0LC_0RG---_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0LA0RB_1RE0LF_1LA0RC_0LG---_0RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_13 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA1LB_1RC0LE_0RD1LF_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0LA1RB_1LC0RE_0LD1RF_1RA0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_14 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RF1RA_1RE0LB_1LD0RG_1LG1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0LF1LA_1LE0RB_1RD0LG_1RG1LC_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_15 : ~halts (TM_from_str "1RB1RD_1LC0LD_1LD1LC_0RA1LE_0LG0LF_1RD1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_1RD1RC_0LA1RE_0RG0RF_1LD1LA_---0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1556_16 : ~halts (TM_from_str "1RB1RD_1LC0LD_1LF0RD_0RF1LE_1LC0RG_1RE0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_1RF0LD_0LF1RE_1RC0LG_1LE0RB_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_17 : ~halts (TM_from_str "1RB1RD_1LC0LD_1RF1RA_1RE0LB_1LD0RG_1RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_1LF1LA_1LE0RB_1RD0LG_1LA0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_18 : ~halts (TM_from_str "1RB1RD_1LC0LE_0LA1LD_1RE0LG_1LF0RA_---1LB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0RA1RD_1LE0RG_1RF0LA_---1RB_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_19 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RD0LC_1RA0RA_---1LF_1RD1LG_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LD0RC_1LA0LA_---1RF_1LD1RG_0LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_20 : ~halts (TM_from_str "1RB1RD_1LC0LE_1LD0LD_1RE0LC_0RF0RG_1RA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1RD0RD_1LE0RC_0LF0LG_1LA0RD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_21 : ~halts (TM_from_str "1RB1RD_1LC0LE_1LD0LD_1RE0LC_0RF0RG_1RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1RD0RD_1LE0RC_0LF0LG_1LA0RD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_22 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_0RE0RG_1RB0LF_1RG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_0LE0LG_1LB0RF_1LG1RE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_23 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA1LB_0RF0RE_1RG1LC_1RE0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA1RB_0LF0LE_1LG1RC_1LE0LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1556_24 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RD0LB_0RF1RE_0LC1RG_0RA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LD0RB_0LF1LE_0RC1LG_0LA0RF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
