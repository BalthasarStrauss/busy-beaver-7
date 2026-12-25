(* CTL7D_369.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 369) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_00 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0LC_1RD1LA_0LF---_1LB1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RD0RC_1LD1RA_0RF---_1RB1LG_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_01 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RF1LD_1LA0LC_0RC0RD_1RG---_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LF1RD_1RA0RC_0LC0LD_1LG---_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_02 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE0RB_1RF1RG_1RA0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE0LB_1LF1LG_1LA0LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE0RG_1RF0LG_1RA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE0LG_1LF0RG_1LA0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_04 : ~halts (TM_from_str "1RB0LB_1RC---_0RD0RA_1LE1RC_0LF0LE_1RG0LD_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_0LD0LA_1RE1LC_0RF0RE_1LG0RD_1LG1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_05 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1LA_1LC1RE_0RF0RG_1LG1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1RA_1RC1LE_0LF0LG_1RG1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_06 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0LA_0LE1LA_0RG0RF_1RE---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0RA_0RE1RA_0LG0LF_1LE---_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_07 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0LD_1LA0RE_1RF---_1RB1RG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0RD_1RA0LE_1LF---_1LB1LG_0LB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_08 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RB_1LA0LE_1LB0RF_1RG---_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LB_1RA0RE_1RB0LF_1LG---_1LE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_09 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_0RA1LB_0RG1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_0LA1RB_0LG1LA_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_10 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA0RE_1RA1LG_1LF0LF_0RB---_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RA0LE_1LA1RG_1RF0RF_0LB---_0RE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_11 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0LC_1RB1LA_0RF0LD_0RA1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD0RC_1LB1RA_0LF0RD_0LA1LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_12 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1LC_1LE0LA_1RF---_0LC0RG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1RC_1RE0RA_1LF---_0RC0LG_1LF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_369_13 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RE_1RB0LA_0RC---_0LC1RG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LE_1LB0RA_0LC---_0RC1LG_0LD0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_14 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RB_---1LE_1LB0LF_1LE0LA_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LB_---1RE_1RB0RF_1RE0RA_0RA1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_15 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD1RF_1RE0RA_1LC0LE_1LA1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1LD1LF_1LE0LA_1RC0RE_1RA1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_16 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_1RC0LA_1RE0RF_1RD0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_1LC0RA_1LE0LF_1LD0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_17 : ~halts (TM_from_str "1RB0LB_1RC1LD_1RD1RF_1LB1RE_0RA1LA_0RG1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1LD1LF_1RB1LE_0LA1RA_0LG1LF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_18 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LA1RA_1LE0LG_0LF1LD_0RC---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0RA1LA_1RE0RG_0RF1RD_0LC---_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_19 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_0RB1LC_1RF0RB_0RA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_0LB1RC_1LF0LB_0LA0LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_20 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_0RB1LC_1RF0RB_0RA1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_0LB1RC_1LF0LB_0LA1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_21 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD---_0LE1RA_1LF1LE_0RA0LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1LD---_0RE1LA_1RF1RE_0LA0RG_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_22 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD0LC_1LE1LA_0LF---_0RA1LD_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_0LD0RC_1RE1RA_0RF---_0LA1RD_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_23 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0LG_0RB0LE_1LG0RF_1RE---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD0RG_0LB0RE_1RG0LF_1LE---_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_369_24 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD1RE_1RC0LA_1RE0RF_1RD1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD1LE_1LC0RA_1LE0LF_1LD1RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
