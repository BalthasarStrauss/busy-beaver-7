(* CTL7D_2242.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2242) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_00 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LC_0LE1RA_1LC1LE_0RE0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD0RC_0RE1LA_1RC1RE_0LE0RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_01 : ~halts (TM_from_str "1RB0RF_1LC---_0LE0LD_1LC1LD_1LF0RG_1RG1LG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RE0RD_1RC1RD_1RF0LG_1LG1RG_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_02 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1LC_1RE0LE_0LC1RF_0LG1RA_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RD1RC_1LE0RE_0RC1LF_0RG1LA_0LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_03 : ~halts (TM_from_str "1RB0RF_1LC---_1LF0LD_1RE0LC_1LD0RA_1LD0RG_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF0RD_1LE0RC_1RD0LA_1RD0LG_0RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_04 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RD0LB_0RG1RE_1LA0RF_0LF1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LD0RB_0LG1LE_1RA0LF_0RF1LD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2242_05 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LF1LA_0RG0RE_0LB---_1RG0LC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0RF1RA_0LG0LE_0RB---_1LG0RC_0LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_06 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LF0LD_1RA0LG_---0RC_1RD0LB_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0RF0RD_1LA0RG_---0LC_1LD0RB_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_07 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_0LE0LF_0RB1LB_1LG0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA1RD_0RE0RF_0LB1RB_1RG0LC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_08 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_1RE1LF_0RB1LB_1LG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA1RD_1LE1RF_0LB1RB_1RG0LE_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_09 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD0LC_1LE1LG_1RB---_1RA1RF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RD0RC_1RE1RG_1LB---_1LA1LF_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_10 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RD0LB_1RE0RC_0RA0RG_0LE1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LD0RB_1LE0LC_0LA0LG_0RE1RB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_11 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD1LC_1RE0LB_0LA1RE_0RE---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD1RC_1LE0RB_0RA1LE_0LE---_1RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_12 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RA0RD_1RF1LE_1LF1LB_1RC0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LA0LD_1LF1RE_1RF1RB_1LC0RF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0RD_1LG1RC_1LA1LC_---1RD_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0LD_1RG1LC_1RA1RC_---1LD_0RC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC0LG_1LF0LE_1RA0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RC0RG_1RF0RE_1LA0RC_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_15 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RE1LD_1LB0LD_---1RA_0RG0RB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0LE1RD_1RB0RD_---1LA_0LG0LB_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_16 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1RA0LG_0RF0RF_0LD1LD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---0RD_1LA0RG_0LF0LF_0RD1RD_1RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_17 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LE0LD_1LC1LC_1RA0LC_1LA0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RE0RD_1RC1RC_1LA0RC_1RA0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_18 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RA1LD_0RD0LC_0LA1RF_0RG0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LA1RD_0LD0RC_0RA1LF_0LG0LC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_19 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LB_1RD0LA_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RB_1LD0RA_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_20 : ~halts (TM_from_str "1RB0RF_1LC0RG_---0LD_1RE1LD_0RF1LC_1RA0LF_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_---0RD_1LE1RD_0LF1RC_1LA0RF_0LC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_21 : ~halts (TM_from_str "1RB0RF_1LC0RG_---1LD_1RE1LB_1LG0LA_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_---1RD_1LE1RB_1RG0RA_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2242_22 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LA1LD_1RE1LC_---1RF_1LG1RB_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RA1RD_1LE1RC_---1LF_1RG1LB_1LE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_23 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD0LB_1RE0RE_0LG0LA_1RA0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD0RB_1LE0LE_0RG0RA_1LA0RC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2242_24 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LE0LD_1LE0RB_1RA0LB_1RA0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0RE0RD_1RE0LB_1LA0RB_1LA0LC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
