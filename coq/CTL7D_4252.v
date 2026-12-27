(* CTL7D_4252.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4252) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_00 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LA1RB_0RD1RE_0RB1LF_---0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1RA1LB_0LD1LE_0LB1RF_---0RG_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_01 : ~halts (TM_from_str "1RB0RG_1LC1LF_---0LD_1LE0LE_0RF1LB_1LG1RA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_---0RD_1RE0RE_0LF1RB_1RG1LA_1RD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_02 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RD1RC_1LE0RA_0RG0LF_1LC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LD1LC_1RE0LA_0LG0RF_1RC0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_03 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RD1RC_1LE0RA_1RF0LF_1LC0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LD1LC_1RE0LA_1LF0RF_1RC0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LD_1RA0LC_0RF1RB_0LB0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RD_1LA0RC_0LF1LB_0RB0LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_05 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LE0LD_0LC0RA_1RF0RC_0RA1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RE0RD_0RC0LA_1LF0LC_0LA1LB_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1LC0LG_1RA---_1RF0RE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RE0RD_1RC0RG_1LA---_1LF0LE_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_1LC0LC_0LB0RC_1RA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_1RC0RC_0RB0LC_1LA0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RF0LD_1RE1LC_1LF---_1RA0LC_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LF0RD_1LE1RC_1RF---_1LA0RC_1LF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_09 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LD0LC_1RE1RB_0RD1RF_1LG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_0RD0RC_1LE1LB_0LD1LF_1RG---_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_10 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1RE_1RE1LF_1LF0LE_1LG1LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0LD1LE_1LE1RF_1RF0RE_1RG1RD_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_11 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1RA_0LE0RB_1LF1LE_0LB0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_0LD1LA_0RE0LB_1RF1RE_0RB0LE_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4252_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_0RD1RF_1LE1RA_0LB0LE_0RB0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_0LD1LF_1RE1LA_0RB0RE_0LB0LE_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RD_0RF1LE_0LB0RD_1LG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB0LD_0LF1RE_0RB0LD_1RG---_1LA1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_0LD1LE_1RB0LF_1LE0RF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_0RD1RE_1LB0RF_1RE0LF_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_15 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RF_1LE0LE_1RB0LD_0LF0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LF_1RE0RE_1LB0RD_0RF0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_16 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RB_1LE0LD_0LF1LF_1RA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LB_1RE0RD_0RF1RF_1LA0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_17 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD1RA_1LE0LD_1LF1LE_1RC---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1RD1LA_1RE0RD_1RF1RE_1LC---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_18 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD1RC_1LE0RA_1RB0LF_1LC0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1LD1LC_1RE0LA_1LB0RF_1RC0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_19 : ~halts (TM_from_str "1RB1LA_0LA1LC_0RE0LD_1RC0LA_1LD1RF_0RG0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_0LE0RD_1LC0RA_1RD1LF_0LG0LD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_20 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RD1LB_1RE---_0LG1RF_1LC0RE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LD1RB_1LE---_0RG1LF_1RC0LE_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_21 : ~halts (TM_from_str "1RB1LA_0LC0RD_0RB1LC_1LE1RD_1LF0LA_1RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LD_0LB1RC_1RE1LD_1RF0RA_1LA1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_22 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RE1LD_0LC0LC_1RA1RG_1LC0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_1LE1RD_0RC0RC_1LA1LG_1RC0LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_23 : ~halts (TM_from_str "1RB1LA_0RC0LC_1RD1RA_1LE1RD_0LA1LF_1LD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RC_1LD1LA_1RE1LD_0RA1RF_1RD1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4252_24 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_0LB1RG_0LA1LF_1LE0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_0RB1LG_0RA1RF_1RE0LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
