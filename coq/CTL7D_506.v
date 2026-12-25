(* CTL7D_506.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 506) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_00 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RC_---0LE_1RF1LE_0RA1RB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD1LC_---0RE_1LF1RE_0LA1LB_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_01 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0RD_0RE0LE_1LF1LA_0LA---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD0LD_0LE0RE_1RF1RA_0RA---_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_02 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0RG_1LE1RF_---0LD_1LG1RA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD0LG_1RE1LF_---0RD_1RG1LA_1RA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_03 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD---_0RE0LE_1RA0LF_1RE0LA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD---_0LE0RE_1LA0RF_1LE0RA_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_04 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD---_0RE0LE_1RA1LF_1RG0RA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD---_0LE0RE_1LA1RF_1LG0LA_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_05 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD0LC_1LE1RD_1LA0LF_---0RD_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD0RC_1RE1LD_1RA0RF_---0LD_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_06 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD0RE_0LA1LD_0RF0LA_0LA1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD0LE_0RA1RD_0LF0RA_0RA1RB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_07 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD0RE_0LA1LD_0RF0LE_0LA1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD0LE_0RA1RD_0LF0RE_0RA1RB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_08 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD1LC_1LA1LD_0RB0LF_1RE---_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD1RC_1RA1RD_0LB0RF_1LE---_0RE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_09 : ~halts (TM_from_str "1RB0LG_1RC0RE_0RD0RG_0RE---_1RF0RG_1LG0RB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0LD0LG_0LE---_1LF0LG_1RG0LB_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_506_10 : ~halts (TM_from_str "1RB0LG_1RC0RE_0RD1RE_1LA0LA_1RF1RB_1LA---_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0LD1LE_1RA0RA_1LF1LB_1RA---_1RD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_11 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LC0LD_1RD1LA_1RF---_1RA0RC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RC0RD_1LD1RA_1LF---_1LA0LC_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_12 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG0LG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG0RG_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_13 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG0LG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG0RG_0LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_14 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG0LG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG0RG_0LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_15 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1LG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1RG_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_16 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1LG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1RG_0LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_17 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1LG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1RG_0LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_18 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1RB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1LB_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_19 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1RB_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1LB_0LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_20 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1RB_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1LB_0LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_21 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1RB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1LB_0LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_22 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0LD_1LA0LC_0RF0RD_0LB0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0RD_1RA0RC_0LF0LD_0RB0LD_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_23 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0LD_1LA0LC_1RF0RD_1LD1LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0RD_1RA0RC_1LF0LD_1RD1RB_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_506_24 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0LE_0LA0LE_1RA0LF_0LC0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0RE_0RA0RE_1LA0RF_0RC0RB_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
