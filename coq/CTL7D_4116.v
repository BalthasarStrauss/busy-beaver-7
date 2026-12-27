(* CTL7D_4116.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4116) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_00 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1LG_0RE0LD_1LF1RA_0LC1RB_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1RG_0LE0RD_1RF1LA_0RC1LB_1RF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_01 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LF1RD_1RE1LA_1RC---_1LG0LF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_1RF1LD_1LE1RA_1LC---_1RG0RF_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_02 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA1RD_1RF---_1LD0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1LE_1RA1LD_1LF---_1RD0LG_0LF1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_03 : ~halts (TM_from_str "1RB0LA_1LB1RC_0RG1RD_0LE1RE_1RF1LE_1LA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB1LC_0LG1LD_0RE1LE_1LF1RE_1RA0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_04 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RB0LD_1LE0RC_0LF1LD_1LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LA_0LB0RD_1RE0LC_0RF1RD_1RA0RG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_05 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RE1RD_0RG1LE_0LF0LE_1LA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LE1LD_0LG1RE_0RF0RE_1RA0LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LA0LD_1LE1LG_1RF0LB_0RC1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RA0RD_1RE1RG_1LF0RB_0LC1LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_07 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LE0LD_0RB0LG_1LF0RA_0RB0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RE0RD_0LB0RG_1RF0LA_0LB0LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_08 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LA0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_09 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RA1LD_1RE1LF_---0RC_0LB0RD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1LA1RD_1LE1RF_---0LC_0RB0LD_1RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_10 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RE0LD_1LC0LC_0RA1RF_0RG---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1LE0RD_1RC0RC_0LA1LF_0LG---_1LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_11 : ~halts (TM_from_str "1RB0LA_1RC0LA_0RD0LG_1RE1LF_1RF0RB_1LC1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_0LD0RG_1LE1RF_1LF0LB_1RC1LF_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_12 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD0RG_1RG0RE_0RF---_0LG0RC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD0LG_1LG0LE_0LF---_0RG0LC_1RA1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_13 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0LG_1RB1LE_1LD1LF_1LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0RG_1LB1RE_1RD1RF_1RA0RD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4116_14 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD0RC_0RF0LE_0LD0LB_0RA1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD0LC_0LF0RE_0RD0RB_0LA1LD_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_15 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD0RF_0RC1LE_0LD0LB_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1RD0LF_0LC1RE_0RD0RB_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_16 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD1RE_1LF0RC_1RD0RA_1RA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1RD1LE_1RF0LC_1LD0LA_1LA1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_17 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0RD_1RF1LE_1RF0LB_---0RA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD0LD_1LF1RE_1LF0RB_---0LA_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4116_18 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RC_0RF0LE_0LD0LB_0RA1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LC_0LF0RE_0RD0RB_0LA1LD_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_19 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD1LD_0LE0RF_1RA1LE_1RE1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD1RD_0RE0LF_1LA1RE_1LE1RC_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_20 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RA1LD_1LC0LG_0LF0RF_---0RA_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_1LA1RD_1RC0RG_0RF0LF_---0LA_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_21 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LA0LF_---1LE_1LF0LB_0RG1RF_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RD_1RA0RF_---1RE_1RF0RB_0LG1LF_1RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_22 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RE_1LE---_0LA1LF_0LA1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LE_1RE---_0RA1RF_0RA1RG_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_23 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RG_0LE1LE_1LG0RF_1LE---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LG_0RE1RE_1RG0LF_1RE---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4116_24 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA1LF_1RE0RA_1LD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1LE_0RA1RF_1LE0LA_1RD1RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
