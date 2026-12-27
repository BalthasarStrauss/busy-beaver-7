(* CTL7D_5547.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5547) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_00 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LB1RD_0RC0RE_1LE0RA_0RG0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1RB1LD_0LC0LE_1RE0LA_0LG0RF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_01 : ~halts (TM_from_str "1RB0RF_0LC---_1RA1LD_1LE0LG_1RA1RC_1RE0LD_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LA1RD_1RE0RG_1LA1LC_1LE0RD_0LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_---1LD_1RB0LC_0RF1RE_1LG0LA_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_---1RD_1LB0RC_0LF1LE_1RG0RA_1RF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_03 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RA1LD_1LA0LD_1RD1RF_1RB0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_0LA1RD_1RA0RD_1LD1LF_1LB0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_04 : ~halts (TM_from_str "1RB0RF_0LC1LA_---1LD_0RE0LG_1RA0LF_0LD0RF_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RA_---1RD_0LE0RG_1LA0RF_0RD0LF_1RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_05 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LE1LD_0LE1LB_0RA0LG_1RD0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_1RE1RD_0RE1RB_0LA0RG_1LD0LA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_06 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RC_1LE1LA_0LF0LA_0RB1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LC_1RE1RA_0RF0RA_0LB1RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_07 : ~halts (TM_from_str "1RB0RF_0RC1LF_1LD1LG_1LE1LF_0RA0LC_1LC1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RF_1RD1RG_1RE1RF_0LA0RC_1RC1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_08 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0RG_0LE1LD_0RB1LE_1LC1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0LG_0RE1RD_0LB1RE_1RC1RD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_09 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0RG_0LE1LD_0RB1LE_1LF1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0LG_0RE1RD_0LB1RE_1RF1RD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_10 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RA0LD_1RA0LG_1LB0RF_0RD1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LA0RD_1LA0RG_1RB0LF_0LD1LF_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_11 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RF1LD_0RE0LB_1RA1RE_0RG0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LF1RD_0LE0RB_1LA1LE_0LG0RC_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5547_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_0LE0LG_1LB0LB_1RA0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_0RE0RG_1RB0RB_1LA0LC_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_13 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LD1RD_1RF0LE_1LD0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0RD1LD_1LF0RE_1RD0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_14 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LB1RD_1LE0RD_0LE1RA_0RC0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_1RB1LD_1RE0LD_0RE1LA_0LC0LG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_15 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RB0LD_0LE---_1LF1LC_1RG1LD_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0LB0RD_0RE---_1RF1RC_1LG1RD_0LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_16 : ~halts (TM_from_str "1RB0RF_1LC1LA_0RE1LD_1LB0LD_0RD1RE_0LE0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0LE1RD_1RB0RD_0LD1LE_0RE0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LC0LD_1LE1LG_1LF---_1LA0RA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RC0RD_1RE1RG_1RF---_1RA0LA_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_18 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RG_0RA1LE_0LE1RA_0RB0RC_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LG_0LA1RE_0RE1LA_0LB0LC_1RG0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_19 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LF_1RE0RE_1RF1LC_1RA0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RF_1LE0LE_1LF1RC_1LA0RG_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_20 : ~halts (TM_from_str "1RB0RF_1RC1LE_1RD0LC_1LB0RG_0RA1LC_1RC1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1LD0RC_1RB0LG_0LA1RC_1LC1LA_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_21 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LC0LD_1RA1LD_0RB1LF_0LE1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RC0RD_1LA1RD_0LB1RF_0RE1RE_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_22 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LC0LD_1RA1LD_0RB1LF_1LE1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RC0RD_1LA1RD_0LB1RF_1RE1RE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_23 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LB1RD_1RE0LB_1RC0LA_0LD1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1RB1LD_1LE0RB_1LC0RA_0RD1RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5547_24 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD---_0LD1RA_1LF0RA_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD---_0RD1LA_1RF0LA_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
