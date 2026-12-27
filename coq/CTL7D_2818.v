(* CTL7D_2818.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2818) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_00 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1RG_1LA0LD_0RD0RA_0LF0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD1LG_1RA0RD_0LD0LA_0RF0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_01 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_1RA1LE_---0LF_0RG0LD_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_1LD1RC_1LA1RE_---0RF_0LG0RD_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_02 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE1LA_0RF1RE_0LA1LD_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE1RA_0LF1LE_0RA1RD_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_03 : ~halts (TM_from_str "1RB0LG_0LC0RC_1LA1RD_0RE1RC_0RF---_1LF1RG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1RA1LD_0LE1LC_0LF---_1RF1LG_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_04 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RD1LC_0RE1RD_1LF1RE_0RG1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RA_1LD1RC_0LE1LD_1RF1LE_0LG1RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_05 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LB_0RE0LF_1LA1RD_---1RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RB_0LE0RF_1RA1LD_---1LE_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_06 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LA1LA_0RE0RC_1LF0RG_1LC---_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1RA1RA_0LE0LC_1RF0LG_1RC---_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_07 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE0LG_0RC0LD_1LD1RA_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_1RE0RG_0LC0RD_1RD1LA_0RF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_08 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RF_1RE1LA_1LC0LC_1RD1LE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LF_1LE1RA_1RC0RC_1LD1RE_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_09 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RF_0LE0LD_1RE0LC_1RG1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LF_0RE0RD_1LE0RC_1LG1LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_10 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_0LE1LF_1RB1LD_1LE1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_0RE1RF_1LB1RD_1RE1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_11 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE0LA_---0LF_1LC1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE0RA_---0RF_1RC1RG_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_12 : ~halts (TM_from_str "1RB0LG_0RC0RC_1RD1LA_1LE0RC_---1LF_1LA1LE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1LD1RA_1RE0LC_---1RF_1RA1RE_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_13 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0LA_1LB0RB_0LF0LB_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0RA_1RB0LB_0RF0RB_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_14 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD1LA_0RE0LB_1LB0RF_0LC1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD1RA_0LE0RB_1RB0LF_0RC1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_15 : ~halts (TM_from_str "1RB0LG_0RC1RD_1RD---_1LE0RB_0LF1LD_0LA0RD_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1LD---_1RE0LB_0RF1RD_0RA0LD_0RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_16 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LD0LC_0RE1LF_1RE0RA_0LA0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0RD0RC_0LE1RF_1LE0LA_0RA0RB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_17 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LD_1RE1LD_0RB1LA_0RG---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD0RD_1LE1RD_0LB1RA_0LG---_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_18 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LE1LD_1RE1LC_1RA0LF_---0LD_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RE1RD_1LE1RC_1LA0RF_---0RD_0LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_19 : ~halts (TM_from_str "1RB0LG_1LC1LB_0RE0LD_0LB0LA_0RF1RE_1LD0RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_0LE0RD_0RB0RA_0LF1LE_1RD0LF_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_20 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LC0LD_1LA1LA_0RF---_1RB0RC_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RC0RD_1RA1RA_0LF---_1LB0LC_1RF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_21 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LA1RD_---1LE_1LD0LF_1RA0RB_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RA1LD_---1RE_1RD0RF_1LA0LB_0RD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_22 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RG_1RE---_1RF0RE_0LC1RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LG_1LE---_1LF0LE_0RC1LD_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2818_23 : ~halts (TM_from_str "1RB0LG_1RC1LA_1RD1LC_1LE0RC_---1LF_1LA1LD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RA_1LD1RC_1RE0LC_---1RF_1RA1RD_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2818_24 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RC_0LF0RE_1RD1RE_---1LA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LC_0RF0LE_1LD1LE_---1RA_0RE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
