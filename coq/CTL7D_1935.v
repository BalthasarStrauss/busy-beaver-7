(* CTL7D_1935.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1935) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_00 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RF1LD_1RE---_1LB0RF_0LE1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LF1RD_1LE---_1RB0LF_0RE1LG_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RF1LD_0LE1LB_1LA0RA_0LD0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0LF1RD_0RE1RB_1RA0LA_0RD0LA_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE1LA_---1RC_1LF1LB_1RC1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LE1RA_---1LC_1RF1RB_1LC1RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LC_1LE---_1LA0RF_0RB1LE_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD1RC_1RE---_1RA0LF_0LB1RE_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1935_04 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RB0LD_1LE0RF_0LF1LD_1LA0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LB0RD_1RE0LF_0RF1RD_1RA0RE_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_05 : ~halts (TM_from_str "1RB0LG_1LC1RB_---0RD_1LC0RE_1LF1LA_1LG1LD_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---0LD_1RC0LE_1RF1RA_1RG1RD_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_06 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LA0LC_0RE---_1LC0RF_1LF1RA_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RA0RC_0LE---_1RC0LF_1RF1LA_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD---_0LE0LB_1RF1RA_1LG1LF_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD---_0RE0RB_1LF1LA_1RG1RF_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0LE_1LE1LG_0LF0LE_1RF0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0RE_1RE1RG_0RF0RE_1LF0LB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_09 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_1LB0LE_0RE1LF_1RA---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LA_1RB0RE_0LE1RF_1LA---_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_10 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD0RA_1LE1RD_1RD1LF_0LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD0LA_1RE1LD_1LD1RF_0RA0RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_11 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RF_1LE0LD_1LA0LB_0RA1RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD1LF_1RE0RD_1RA0RB_0LA1LC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_12 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB0LB_1LA0RE_0LF0LA_1RD---_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB0RB_1RA0LE_0RF0RA_1LD---_1LF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_13 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0RB_0RE1RD_0LF0RA_1LC1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_0LD0LB_0LE1LD_0RF0LA_1RC1RA_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_14 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD---_1RE1LG_0RF0LF_1RG1RA_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD---_1LE1RG_0LF0RF_1LG1LA_1RE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_15 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0RA_0RE0RG_0LF---_0LA1LB_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0LA_0LE0LG_0RF---_0RA1RB_1LF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_16 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0RA_1LE1LD_0RB0LF_---0LD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0LA_1RE1RD_0LB0RF_---0RD_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_17 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LA1LE_---1LF_1RE1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RA1RE_---1RF_1LE1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_18 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RF_0RD0LE_1LA1LD_1LE1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LF_0LD0RE_1RA1RD_1RE1LB_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_19 : ~halts (TM_from_str "1RB0LG_1RC1RE_0RD0RB_1LA---_1LF0LG_1LA1LE_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0LD0LB_1RA---_1RF0RG_1RA1RE_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_20 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RF_0LA1LE_1RA1LD_1RC1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LF_0RA1RE_1LA1RD_1LC1LA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_21 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD1LA_0RE---_1LA0RA_1LG0LG_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0LD1RA_0LE---_1RA0LA_1RG0RG_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_22 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_0LE1LC_1RF---_1LF1LB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_0RE1RC_1LF---_1RF1RB_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_23 : ~halts (TM_from_str "1RB0RA_0LC0LE_1RC1LD_0LB0RA_---1LF_1LG1LC_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_1LC1RD_0RB0LA_---1RF_1RG1RC_1LG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1935_24 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE0LD_1LC1LG_0RF1LF_1LC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE0RD_1RC1RG_0LF1RF_1RC1LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
