(* CTL7D_6143.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6143) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_00 : ~halts (TM_from_str "1RB0LG_0RC1LA_0RD0RB_1LE---_0LE1RF_1RB0LC_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RA_0LD0LB_1RE---_0RE1LF_1LB0RC_1LF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_01 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD0RA_1LE0LD_0LA1LF_1LB0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD0LA_1RE0RD_0RA1RF_1RB0LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_02 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LA1LD_1RE0RD_1LB1RD_1LB0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RA1RD_1LE0LD_1RB1LD_1RB0RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_03 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RF_0RF0LE_0RD0LD_1RB---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1LF_0LF0RE_0LD0RD_1LB---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_04 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_---0LE_1LA1RB_1RC0RF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LF_---0RE_1RA1LB_1LC0LF_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_05 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE1LC_1LF---_0LC0LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE1RC_1RF---_0RC0RE_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_06 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LD0LC_1LA0LB_1LD0RF_1RE0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0RD0RC_1RA0RB_1RD0LF_1LE0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_07 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RG0LD_0RE1LB_1RF---_1RA0LC_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LG0RD_0LE1RB_1LF---_1LA0RC_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_08 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD1LC_1LE0LF_1LA0LD_1LG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1LD1RC_1RE0RF_1RA0RD_1RG0LA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_09 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_1RE0RG_1LF1LE_0RA0LE_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LD_1RA---_1LE0LG_1RF1RE_0LA0RE_1LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_10 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD1RD_1LF1RE_1LD0RB_1LG---_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RD1LD_1RF1LE_1RD0LB_1RG---_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_11 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LC1RA_1LC---_0RF0RE_0RD0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RC1LA_1RC---_0LF0LE_0LD0RG_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_12 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0LC_0RE1LC_1RF1RE_0RG1LF_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD0RC_0LE1RC_1LF1LE_0LG1RF_0RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_13 : ~halts (TM_from_str "1RB0RE_0RC0LE_0RD1RD_1LE1RC_0LF1LB_1LG0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RE_0LD1LD_1RE1LC_0RF1RB_1RG0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_14 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RB1LD_1RA0LF_---1RD_1LC0LB_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0LB1RD_1LA0RF_---1LD_1RC0RB_1RF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_15 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1LE0LG_1RF0RE_0LC1RB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1RE0RG_1LF0LE_0RC1LB_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_16 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD0RB_0RA0LE_1LG1LF_0LC---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD0LB_0LA0RE_1RG1RF_0RC---_1LB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_17 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD0RE_1LE1RA_1LB1LF_1RG0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RD0LE_1RE1LA_1RB1RF_1LG0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_18 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0LE_0RA1LF_0RD---_0LG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD0RE_0LA1RF_0LD---_0RG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_19 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LA1LD_1LE---_0LB0RF_1LB0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RA1RD_1RE---_0RB0LF_1RB0LG_1LF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0LD_0RE0LC_1LF---_0LB---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0RD_0LE0RC_1RF---_0RB---_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_21 : ~halts (TM_from_str "1RB1LA_1LB0LC_0RD0LB_1RE---_0LE0RF_1RA1RG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RB0RC_0LD0RB_1LE---_0RE0LF_1LA1LG_1LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_22 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LD1RC_0RB0LE_1LA1LG_1RB0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RD1LC_0LB0RE_1RA1RG_1LB0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6143_23 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD0RF_1LE0LD_1LA1LG_0LB1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD0LF_1RE0RD_1RA1RG_0RB1RA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6143_24 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LF_1RE0RD_0RB1RG_1LB0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RF_1LE0LD_0LB1LG_1RB0RC_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
