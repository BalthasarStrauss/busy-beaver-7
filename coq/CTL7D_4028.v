(* CTL7D_4028.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4028) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_00 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD0LF_1RE0RA_1LF1LD_1LC0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LG_1LD0RF_1LE0LA_1RF1RD_1RC0RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_01 : ~halts (TM_from_str "1RB0LB_1LC---_1RF0LD_1RE0RB_0RC0LF_1LG0RE_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1LF0RD_1LE0LB_0LC0RF_1RG0LE_0RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_02 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF1RG_1LC0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF1LG_1RC0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_03 : ~halts (TM_from_str "1RB0LB_1LC0LD_---1LA_1LE1RA_1RF0LD_0RG0RE_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_---1RA_1RE1LA_1LF0RD_0LG0LE_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_04 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RD0LB_1RA0RC_1LG1LF_0RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_1LD0RB_1LA0LC_1RG1RF_0LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_05 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LA0RD_---0LE_0RF0RG_1RC1RE_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1RA0LD_---0RE_0LF0LG_1LC1LE_0LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_---1LD_1RB0LF_0LA1RA_1LG1LD_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_---1RD_1LB0RF_0RA1LA_1RG1RD_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA1LF_0RA0RC_1RE1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA1RF_0LA0LC_1LE1RG_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_08 : ~halts (TM_from_str "1RB0LB_1LC1RB_0LA0LD_1RE0LD_0RF0RG_0RB1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_0RA0RD_1LE0RD_0LF0LG_0LB1LD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_09 : ~halts (TM_from_str "1RB0LB_1LC1RD_0RF1LD_1RC0LE_1RC0LA_1RA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_0LF1RD_1LC0RE_1LC0RA_1LA1LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_10 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RF1RD_0LF0RE_1LD1RD_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_0LF1LD_0RF0LE_1RD1LD_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_11 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1LF_1RE---_0RF0RG_1LG1RB_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1RF_1LE---_0LF0LG_1RG1LB_0RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_12 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LD0RF_1RF0RE_1RD1RG_1LF0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0RD0LF_1LF0LE_1LD1LG_1RF0RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_13 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RE0LE_1RB0LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LE0RE_1LB0RD_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_14 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_0LF1LC_1RF0RB_0RA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_0RF1RC_1LF0LB_0LA0LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4028_15 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD0RE_0RA0LE_0LD1LD_0RG---_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1RD0LE_0LA0RE_0RD1RD_0LG---_1RB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_16 : ~halts (TM_from_str "1RB0LC_0LA0LD_1LA1LC_0LD1RE_1RF---_0RG1RB_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RD_1RA1RC_0RD1LE_1LF---_0LG1LB_0LB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_17 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD0LB_0LE1LD_1RF0LF_1RC0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD0RB_0RE1RD_1LF0RF_1LC0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_18 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RE1LD_0LC1LC_0RA0RC_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_1LE1RD_0RC1RC_0LA0LC_1LG1RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_19 : ~halts (TM_from_str "1RB0LC_0RC---_0RD0LF_0LE0RE_1RF1LE_1RG1LA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_0LD0RF_0RE0LE_1LF1RE_1LG1RA_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_20 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF0LB_1LG1LC_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF0RB_1RG1RC_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_21 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1LG_1LA0RB_0RG1RF_0RF1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1RG_1RA0LB_0LG1LF_0LF1LA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_22 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RG_0RE1RA_0LD---_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LG_0LE1LA_0RD---_0RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4028_23 : ~halts (TM_from_str "1RB0LC_0RC1RA_1RD1LC_1LA1RE_1RF0RA_---0RG_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1LD1RC_1RA1LE_1LF0LA_---0LG_1RG0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4028_24 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD1RF_1RE0RG_1LF---_0LG1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD1LF_1LE0LG_1RF---_0RG1LA_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
