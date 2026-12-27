(* CTL7D_4184.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4184) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4184_00 : ~halts (TM_from_str "1RB1RC_1LC1LC_1LD0RA_1RC1LE_1LF0LC_0LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RC_1RD0LA_1LC1RE_1RF0RC_0RA0RG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_01 : ~halts (TM_from_str "1RB1RC_1LC1RA_1LG1LD_1RE1LF_1LA0RE_---0RB_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1RG1RD_1LE1RF_1RA0LE_---0LB_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_02 : ~halts (TM_from_str "1RB1RC_1LC1RC_1RD0LD_0RE0LF_1RA0RG_1LB0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1LD0RD_0LE0RF_1LA0LG_1RB0LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_03 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RE_1LG0LC_0RF0LE_0RA1RD_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LE_1RG0RC_0LF0RE_0LA1LD_0LA0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_04 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RG_0LE0LD_1RF1LC_1RE1RA_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LG_0RE0RD_1LF1RC_1LE1LA_0LD0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_05 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_0LG1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_0RG1RE_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_06 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LD1RF_0LE1LD_0RB0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1RD1LF_0RE1RD_0LB0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_07 : ~halts (TM_from_str "1RB1RC_1RC1RA_0LD0RF_1LF1LE_1LC0LE_0LG1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LA_0RD0LF_1RF1RE_1RC0RE_0RG1LB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_08 : ~halts (TM_from_str "1RB1RC_1RC1RA_0LD0RG_1LF1LE_1LC0LE_1RC---_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LA_0RD0LG_1RF1RE_1RC0RE_1LC---_1LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_09 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RC_0LG1LE_1LB1LF_1RA---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LC_0RG1RE_1RB1RF_1LA---_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_10 : ~halts (TM_from_str "1RB1RD_0LB1LC_1LD1RE_0RA0RC_1RF0LE_1LB0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_1RD1LE_0LA0LC_1LF0RE_1RB0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_11 : ~halts (TM_from_str "1RB1RD_0LC0RA_---1LD_1LE1RB_1LF0LG_1RF1RB_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_---1RD_1RE1LB_1RF0RG_1LF1LB_1RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_12 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LB1RD_1RE1RG_0LF1LC_0RB1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_1RB1LD_1LE1LG_0RF1RC_0LB1RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_13 : ~halts (TM_from_str "1RB1RD_1LB1RC_1LE1LD_1LC0RA_0RE0LF_0LG---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1LC_1RE1RD_1RC0LA_0LE0RF_0RG---_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_14 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA1LB_0RF0RE_0RG1LC_1LB0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA1RB_0LF0LE_0LG1RC_1RB0LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_15 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RC1LA_1LE0RF_1RE1LF_0RG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0LC1RA_1RE0LF_1LE1RF_0LG0RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_16 : ~halts (TM_from_str "1RB1RD_1LC0RC_0RF0LD_1LE1LD_1LB1LC_---0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_0LF0RD_1RE1RD_1RB1RC_---0LG_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_17 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE0LD_0RB0LC_1LF0LA_1LD---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RE0RD_0LB0RC_1RF0RA_1RD---_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_18 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LD0RE_0RF1RA_---1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RD0LE_0LF1LA_---1RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_19 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LC_1RE1RA_1LC1RF_0RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RC_1LE1LA_1RC1LF_0LD1LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_20 : ~halts (TM_from_str "1RB1RD_1LC1LG_0LF0LD_0RE0RG_1LB---_0RA0LB_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0RF0RD_0LE0LG_1RB---_0LA0RB_1RE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_21 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LE0LD_1LE0LF_1LF0RG_0RB1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RE0RD_1RE0RF_1RF0LG_0LB1RD_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_22 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LD0LC_1LE1LG_0LF0RE_1RA---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1RD0RC_1RE1RG_0RF0LE_1LA---_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_23 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LF1LD_1LA1LE_---0LC_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RF1RD_1RA1RE_---0RC_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4184_24 : ~halts (TM_from_str "1RB1RD_1LC1RD_0LF0LD_1RE0RB_1RA1RG_1LA0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LD_0RF0RD_1LE0LB_1LA1LG_1RA0RC_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
