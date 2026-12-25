(* CTL7D_595.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 595) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RC1RF_1LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LC1LF_1RG1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_04 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_07 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_08 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LB1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RB1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_09 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LA1LD_1RE0LB_1RG1RF_1LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RA1RD_1LE0RB_1LG1LF_1RG1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_10 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LB_0RE0LF_---1RA_0LG0RG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RB_0LE0RF_---1LA_0RG0LG_1LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LC_1LE0RA_1LF1LE_1RD0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RC_1RE0LA_1RF1RE_1LD0RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LD_0RE0LE_1LA---_1LB0RG_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RD_0LE0RE_1RA---_1RB0LG_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD1LB_1RE0LE_1RA1LA_1RG0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD1RB_1LE0RE_1LA1RA_1LG0RB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_595_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LE0LD_1LC0LG_1LF1LC_0RA1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RE0RD_1RC0RG_1RF1RC_0LA1LE_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_15 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LE1LD_1RE0LB_0LG1RF_1LB1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RE1RD_1LE0RB_0RG1LF_1RB1LA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_16 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LG1LD_1RE0LB_0LA1RF_1LB1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RG1RD_1LE0RB_0RA1LF_1RB1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_17 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RF1RA_1RE0LE_0RB1LG_0LD1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1LF1LA_1LE0RE_0LB1RG_0RD1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_18 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RG1LD_1RE0LB_---1RF_1LB1RA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1LG1RD_1LE0RB_---1LF_1RB1LA_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_19 : ~halts (TM_from_str "1RB0RD_1LC0RG_---0LD_1RE0LE_0RF1LC_1LG1RE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_---0RD_1LE0RE_0LF1RC_1RG1LE_1RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_20 : ~halts (TM_from_str "1RB0RD_1LC0RG_---1RA_1LD0RE_1LG1LF_0LE1LG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_---1LA_1RD0LE_1RG1RF_0RE1RG_1LC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_21 : ~halts (TM_from_str "1RB0RD_1LC0RG_---1RA_1RE0LE_1RF1LB_1LG0LA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_---1LA_1LE0RE_1LF1RB_1RG0RA_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_595_22 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE1LD_0LC0LB_1RF0LE_0RA---_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0RE1RD_0RC0RB_1LF0RE_0LA---_1LE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_595_23 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF1RD_0RF1LE_1RG1LC_1RA0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0RF1LD_0LF1RE_1LG1RC_1LA0RC_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_595_24 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA1LB_1LF0LE_1LD---_1RG0LD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA1RB_1RF0RE_1RD---_1LG0RD_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
