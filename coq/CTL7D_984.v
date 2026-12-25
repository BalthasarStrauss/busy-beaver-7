(* CTL7D_984.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 984) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_00 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE1LA_0RB1RA_1RB1LF_---0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LE1RA_0LB1LA_1LB1RF_---0RG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_01 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE1LA_0RB1RA_1RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LE1RA_0LB1LA_1LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_02 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE1LA_1RB1RA_1RB1LF_---0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LE1RA_1LB1LA_1LB1RF_---0RG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_03 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE1RB_0RC1RG_1LF0LF_1LA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LE1LB_0LC1LG_1RF0RF_1RA0RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_04 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LA1LD_0LE0RG_0RF0LD_1LA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RA1RD_0RE0LG_0LF0RD_1RA1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_05 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LE0LD_0LC1LG_0RF0LA_1RA1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RE0RD_0RC1RG_0LF0RA_1LA1LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_06 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_1RB1LG_0LA0RF_1RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_1LB1RG_0RA0LF_1LB1RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_07 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_1RB1LG_0LA0RF_1RB1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_1LB1RG_0RA0LF_1LB1RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_08 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_1RB1LG_0LF0RF_1RB1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_1LB1RG_0RF0LF_1LB1RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_09 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_1RB1LG_0LF0RF_1RB1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_1LB1RG_0RF0LF_1LB1RF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_10 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD1LB_1LA0LF_0RA0LE_0LG---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD1RB_1RA0RF_0LA0RE_0RG---_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_11 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD1LB_1LA0LF_0RA1RB_0LG---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD1RB_1RA0RF_0LA1LB_0RG---_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_12 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RF1LD_0LE0LG_0RA1LE_1LE1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1LF1RD_0RE0RG_0LA1RE_1RE1LC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_13 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RG0LD_1RA0LC_1RF---_0RC1RF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1LG0RD_1LA0RC_1LF---_0LC1LF_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_14 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RG0LD_1RA0LC_1RF---_0RC1RF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1LG0RD_1LA0RC_1LF---_0LC1LF_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_15 : ~halts (TM_from_str "1RB1LC_1LC0RF_---0LD_0LE1LD_1RA1LG_1RA0RE_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_---0RD_0RE1RD_1LA1RG_1LA0LE_0RF1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_16 : ~halts (TM_from_str "1RB1LC_1LC0RF_---0LD_1LE0LG_1LA0LG_0RC0RG_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_---0RD_1RE0RG_1RA0RG_0LC0LG_1LG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_17 : ~halts (TM_from_str "1RB1LC_1LC0RF_---1LD_0LE0LB_1RA1LE_0RE1RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_---1RD_0RE0RB_1LA1RE_0LE1LG_0LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_18 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LA0LD_1LE0LA_0RB1RG_1RB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0RA0RD_1RE0RA_0LB1LG_1LB1LE_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_19 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LA0LD_1LE0LF_0RB0RG_1RB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0RA0RD_1RE0RF_0LB0LG_1LB1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_20 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LA0LD_1LE0LF_0RB1RG_1RB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0RA0RD_1RE0RF_0LB1LG_1LB1LE_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_21 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LG1LD_1LE0LA_1LA1RE_---1RB_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0RG1RD_1RE0RA_1RA1LE_---1LB_1LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_22 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LA0LD_0RE0LE_0LB0LG_0RA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RA0RD_0LE0RE_0RB0RG_0LA0LE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_23 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LA1LD_1LE---_0LC0RC_0RG1LF_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RA1RD_1RE---_0RC0LC_0LG1RF_1RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_984_24 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LA1LD_1RE0LC_1RB1LA_1RG0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RA1RD_1LE0RC_1LB1RA_1LG0RD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
