(* CTL7D_5798.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5798) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_00 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD1LC_1RE1RG_1LB---_1LG0LA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD1RC_1LE1LG_1RB---_1RG0RA_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_01 : ~halts (TM_from_str "1RB1LA_0RC0RD_1RD1LC_1LE1RA_0LF0LE_---0LG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1LD1RC_1RE1LA_0RF0RE_---0RG_0LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_02 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD---_0LD1RA_1LE0RF_0LA0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD---_0RD1LA_1RE0LF_0RA0LG_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_03 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1LE1RB_---0LF_1RD1LG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_1LD0LB_1RE1LB_---0RF_1LD1RG_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF0LD_0LE0LC_1LB1LD_0RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF0RD_0RE0RC_1RB1RD_0LG1LE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0RB1LE_1RC0LF_1LG0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_0LB1RE_1LC0RF_1RG0LD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_06 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RA1RA_---1RE_1RF0LG_1RB0RC_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_0LA1LA_---1LE_1LF0RG_1LB0LC_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_07 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD1RG_1LE1LD_0LA0LB_0RG0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD1LG_1RE1RD_0RA0RB_0LG0RE_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_08 : ~halts (TM_from_str "1RB1LB_0LB1RC_1RD---_1RE0RG_1LF0RD_1LE0RA_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RB1LC_1LD---_1LE0LG_1RF0LD_1RE0LA_0LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5798_09 : ~halts (TM_from_str "1RB1LB_0LC1LD_---1LA_0RF1LE_1RA0LA_0RE1RG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_---1RA_0LF1RE_1LA0RA_0LE1LG_1LF0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5798_10 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LC0LD_1RE0LD_1RF---_0RG0RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1RC0RD_1LE0RD_1LF---_0LG0LA_1RG0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_11 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LD0RG_0LE0LA_1RF1LF_0LG---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RD_1RD0LG_0RE0RA_1LF1RF_0RG---_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_12 : ~halts (TM_from_str "1RB1LB_0RC1RD_0RD---_1RE0LG_0RF1RA_1LF1LA_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LD_0LD---_1LE0RG_0LF1LA_1RF1RA_0LC0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_13 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RF1RD_1LA1RE_0LC0RA_---0RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0LF1LD_1RA1LE_0RC0LA_---0LG_1LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_14 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RF1RD_1RE0LC_1LA0RA_---0RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0LF1LD_1LE0RC_1RA0LA_---0LG_1LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_15 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RE_1LE0RC_1LF1LB_1RD---_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LE_1RE0LC_1RF1RB_1LD---_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_16 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LA0LE_1LF0LD_1LG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RA0RE_1RF0RD_1RG0LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_17 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LE0LD_1LA1LF_---0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RE0RD_1RA1RF_---0RG_0RB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_18 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0RB_0LE1LG_1LF---_1LA1RA_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0LB_0RE1RG_1RF---_1RA1LA_0RC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_19 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LG0RD_1LE0LF_1LA0RE_1LD0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1RG0LD_1RE0RF_1RA0LE_1RD0RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_20 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD1LG_1LE0RB_1LF0RD_1RE---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD1RG_1RE0LB_1RF0LD_1LE---_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_21 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_0LE0LG_0RB---_1RE0RE_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RF1RD_0RE0RG_0LB---_1LE0LE_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_22 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_1LE0LF_0RB---_0RA1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RG1RD_1RE0RF_0LB---_0LA1RA_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_23 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD1LG_0RE0LA_1LA1RB_1LD0RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_0RD1RG_0LE0RA_1RA1LB_1RD0LF_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5798_24 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD---_1LE1LA_1LE0RB_1LG0RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD---_1RE1RA_1RE0LB_1RG0LE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
