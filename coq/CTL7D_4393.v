(* CTL7D_4393.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4393) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_00 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LE0LG_1LB0RF_0RC1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RE0RG_1RB0LF_0LC1LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG1RD_---1RE_1LF1RC_1RA0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG1LD_---1LE_1RF1LC_1LA0RE_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4393_02 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD---_0LE1LD_1LA0RF_0LC1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD---_0RE1RD_1RA0LF_0RC1LG_1LA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4393_03 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD---_0LE1LD_1LA0RF_0LC1RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD---_0RE1RD_1RA0LF_0RC1LG_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4393_04 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD---_0LE1LD_1LA0RF_0LC1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD---_0RE1RD_1RA0LF_0RC1LG_1LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_05 : ~halts (TM_from_str "1RB0RF_1RC0RE_0RD---_1LE1LD_1LF1LG_1RG0LD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0LD---_1RE1RD_1RF1RG_1LG0RD_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_06 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LA_1RE0LF_1RA1RC_1LC1LF_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0RA_1LE0RF_1LA1LC_1RC1RF_0LD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_07 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LA_1RE0LF_1RA1RC_1LC1LF_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0RA_1LE0RF_1LA1LC_1RC1RF_0LD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_08 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LA_1RE0LF_1RA1RC_1LC1LF_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0RA_1LE0RF_1LA1LC_1RC1RF_0LD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_09 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LC1LD_1LE0LD_1LF---_1RA---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0RC1RD_1RE0RD_1RF---_1LA---_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0LE1LA_1RF0LG_1LA---_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_0RE1RA_1LF0RG_1RA---_1RF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_11 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RA0LD_1RE0LE_0LB---_1LB0RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1LA0RD_1LE0RE_0RB---_1RB0LG_0LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LG0LD_1RA0LE_0RG0LF_1RD1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RG0RD_1LA0RE_0LG0RF_1LD1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_13 : ~halts (TM_from_str "1RB0RG_1RC0RE_0RD---_1LE1LD_1LF1LA_1RA0LD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_0LD---_1RE1RD_1RF1RA_1LA0RD_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4393_14 : ~halts (TM_from_str "1RB0RG_1RC0RE_0RD---_1LE1LD_1LF1LA_1RA0LD_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_0LD---_1RE1RD_1RF1RA_1LA0RD_1LF0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_15 : ~halts (TM_from_str "1RB1LA_0RC0LC_0LD1LE_1LB0LA_0RF1LF_1RB0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RC_0RD1RE_1RB0RA_0LF1RF_1LB0RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RG_1LD0LE_1LF---_0LA1LE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_1RD0LG_1RD0RE_1RF---_0RA1RE_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RG_0LD1LE_1LF0LE_0RG---_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_1RD1LG_0RD1RE_1RF0RE_0LG---_1LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_18 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD0RA_0LE0LF_1RE0LC_0LG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LC_1RD0LA_0RE0RF_1LE0RC_0RG0RD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_19 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD0RA_0LE0LF_1RE0LC_1LG0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LC_1RD0LA_0RE0RF_1LE0RC_1RG0RD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_20 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LC1LD_1LE0LD_1RA---_1LA1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_0RC1RD_1RE0RD_1LA---_1RA1LG_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_21 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RD0LD_1RE0LB_0LA0RF_0LG1RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_1LD0RD_1LE0RB_0RA0LF_0RG1LC_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_22 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD1RC_1RE0RA_1LF0RG_0LA1LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RF_1LD1LC_1LE0LA_1RF0LG_0RA1RF_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_23 : ~halts (TM_from_str "1RB1LB_1LB1LC_1LD0RD_1RE0LF_---1RC_0RC1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB1RC_1RD0LD_1LE0RF_---1LC_0LC1RG_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4393_24 : ~halts (TM_from_str "1RB1LB_1LC1LA_1LD1RC_1RE0LB_1LG0RF_0RG0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1RD1LC_1LE0RB_1RG0LF_0LG0LD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
