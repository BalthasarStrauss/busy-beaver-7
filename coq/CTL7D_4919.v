(* CTL7D_4919.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4919) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_00 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD1RG_0LE1RC_1RF---_0LB1LB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD1LG_0RE1LC_1LF---_0RB1RB_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_01 : ~halts (TM_from_str "1RB0RE_1RC1RC_1RD1RG_0RE0LF_1LF1RA_1LD1LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LC_1LD1LG_0LE0RF_1RF1LA_1RD1RE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_02 : ~halts (TM_from_str "1RB0RE_1RC1RF_0RD0RD_0LE1RA_1LF---_0LG0RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_0LD0LD_0RE1LA_1RF---_0RG0LA_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_03 : ~halts (TM_from_str "1RB0RF_0LC---_1LE1LD_1LC0LG_1RA1LE_1RD0RE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RE1RD_1RC0RG_1LA1RE_1LD0LE_1RC0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_04 : ~halts (TM_from_str "1RB0RF_0LC0RA_0LD1LD_1LE1RD_1LA0LB_0RE1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_0RD1RD_1RE1LD_1RA0RB_0LE1RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_05 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1LC_0LE0LF_1RF0LF_1RB1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1RC_0RE0RF_1LF0RF_1LB1RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_06 : ~halts (TM_from_str "1RB0RF_0LC0RF_---1LD_1LE1LB_1RB0LE_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_---1RD_1RE1RB_1LB0RE_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_07 : ~halts (TM_from_str "1RB0RF_0LC1LB_---1LD_1LE0LD_1RA1RE_1RG1RB_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_---1RD_1RE0RD_1LA1LE_1LG1LB_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_08 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RD1LC_1RG1LE_---0LF_1RD0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LB_1LD1RC_1LG1RE_---0RF_1LD0RD_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4919_09 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RG_1LE0RG_0LF0LB_1LG0LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LG_1RE0LG_0RF0RB_1RG0RC_0RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_10 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD1LF_1LE1RA_0LB0RB_1LG1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1LD1RF_1RE1LA_0RB0LB_1RG1LF_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_11 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD---_1LE1RD_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RD---_1RE1LD_1LA1LF_1RG0LF_0RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_12 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LC0LD_0RA0LA_---1RA_0LG1LF_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RC0RD_0LA0RA_---1LA_0RG1RF_1LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_13 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD1LD_1LE0LC_1RA1LD_0RG1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LF_1RD1RD_1RE0RC_1LA1RD_0LG1LA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_14 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LF_1LE1LF_1RC0LD_1LD1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD0RF_1RE1RF_1LC0RD_1RD1LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_15 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LE1RD_0LG0RB_1RA0LB_1LB1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1RE1LD_0RG0LB_1LA0RB_1RB1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_16 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LE0RD_0RA1LB_1LD1RE_---1RA_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RE0LD_0LA1RB_1RD1LE_---1LA_1LE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_17 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_1LE0LC_0RF1RD_1RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_1RE0RC_0LF1LD_1LG1LB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_18 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC0LC_1RB0LC_0RG0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE1RD_1RC0RC_1LB0RC_0LG0RC_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_19 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LD1LA_0LD1LE_1RF0LC_0LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RD1RA_0RD1RE_1LF0RC_0RE1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_20 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LD1LC_1LE0LB_1RF0LG_1RB1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RD1RC_1RE0RB_1LF0RG_1LB1LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_21 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_1LE0LG_1LB0LD_0RD0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA0RD_1RE0RG_1RB0RD_0LD0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4919_22 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0LC_1RE0RG_1RA1LF_0RC0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RA0RC_1LE0LG_1LA1RF_0LC0RD_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_23 : ~halts (TM_from_str "1RB0RF_1LC0RE_---1LD_1LE1RF_1RC0LG_0LB1RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---1RD_1RE1LF_1LC0RG_0RB1LD_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4919_24 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA0LF_1LD---_1RG0LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA0RF_1RD---_1LG0RC_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
