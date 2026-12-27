(* CTL7D_2964.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2964) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_00 : ~halts (TM_from_str "1RB0LG_1LC1LG_1LD0LC_0RE0RC_---0RF_1RG1RE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_1RD0RC_0LE0LC_---0LF_1LG1LE_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_01 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD0LC_0RB0LE_1LD1LF_1LA1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LD0RC_0LB0RE_1RD1RF_1RA1RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_02 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD0LC_1RD0RE_1LF1RA_1LE---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LD0RC_1LD0LE_1RF1LA_1RE---_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_03 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD1LC_1RE1RB_0RA1RE_---1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD1RC_1LE1LB_0LA1LE_---1LA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_04 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_05 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_1RG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_06 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD1LC_1LE0RC_---0LF_1LA0RB_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1LD1RC_1RE0LC_---0RF_1RA0LB_0RE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LG_0LE0LD_1RF0RB_1RE0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RG_0RE0RD_1LF0LB_1LE0RD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RB_1LE1RA_---0LF_1LG0LE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LB_1RE1LA_---0RF_1RG0RE_1RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_09 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD0RD_1LE1RA_1LF0LE_0LA0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1LD0LD_1RE1LA_1RF0RE_0RA0RC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_10 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RC_1LA1LE_1LC0LF_1RA1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LC_1RA1RE_1RC0RF_1LA1RF_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_11 : ~halts (TM_from_str "1RB0RA_0LB0LC_1RD1LG_0RE0LE_1LF1RA_1LD---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB0RC_1LD1RG_0LE0RE_1RF1LA_1RD---_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_12 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_0LE0RF_1RC---_1RA1LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_0RE0LF_1LC---_1LA1RG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2964_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_0LE1RG_0LF1LB_1LA0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LA_0RD1RC_0RE1LG_0RF1RB_1RA0LC_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_14 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RB1LD_1RE0LA_1LC0RF_1RD---_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_1LB1RD_1LE0RA_1RC0LF_1LD---_0RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_15 : ~halts (TM_from_str "1RB0RA_0LC1LB_0LD1LA_1RE---_1LF0RF_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_0RD1RA_1LE---_1RF0LF_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_16 : ~halts (TM_from_str "1RB0RA_0LC1LD_1LF1LD_1RE1LC_0LC0RF_1RA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RD_1RF1RD_1LE1RC_0RC0LF_1LA0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_17 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LF1LD_0LE0RF_0LC1LC_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RF1RD_0RE0LF_0RC1RC_1RA1RG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_18 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_0LE0LC_0RF0LF_1LG---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_0RE0RC_0LF0RF_1RG---_1RC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_19 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LC_0LE0LA_1LF1RA_1RG---_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RD0RC_0RE0RA_1RF1LA_1LG---_1RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_20 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LA1RD_0RB1LE_---0LF_1RD0LD_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_0RA1LD_0LB1RE_---0RF_1LD0RD_0LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_21 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RE0LD_1LC0LF_1RA0RC_1LD1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1LE0RD_1RC0RF_1LA0LC_1RD1RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_22 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD0LD_0LE1LC_1RF1LG_1RA0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD0RD_0RE1RC_1LF1RG_1LA0RF_---1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_23 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RF_1LE0LE_1RF0LD_1RA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LF_1RE0RE_1LF0RD_1LA0LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2964_24 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD0LA_0LE0RC_1RD1LF_1LE0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1LD0RA_0RE0LC_1LD1RF_1RE0RE_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
