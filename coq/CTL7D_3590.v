(* CTL7D_3590.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3590) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0RC_1RF1LE_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA0LC_1LF1RE_---0LG_1LA0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LE_0LB0LF_1RB1LE_1LC0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RE_0RB0RF_1LB1RE_1RC0RG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LG_1RA0LE_---0LC_1RB1RD_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RG_1LA0RE_---0RC_1LB1LD_0RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_03 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LA_1RE0RB_1RB0LF_1LC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RA_1LE0LB_1LB0RF_1RC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_04 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LA_1RG0LB_0RF1RA_0RD1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RA_1LG0RB_0LF1LA_0LD1LB_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_05 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RE_0LB0LG_0LF0RB_0LF1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LE_0RB0RG_0RF0LB_0RF1LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_06 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD1LG_1RE0LE_1LF1RC_---1LA_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1LD1RG_1LE0RE_1RF1LC_---1RA_0LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_07 : ~halts (TM_from_str "1RB1LC_1LB1RA_1RB0LD_1LA1LE_1RG1LF_0RB1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LA_1LB0RD_1RA1RE_1LG1RF_0LB1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_08 : ~halts (TM_from_str "1RB1LC_1LC0RA_0LD0LB_1LE0LB_1RF---_0LG0RF_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0RD0RB_1RE0RB_1LF---_0RG0LF_1LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_09 : ~halts (TM_from_str "1RB1LC_1LC0RC_1LF1LD_0RE---_0LA1RB_0LG0LF_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LC_1RF1RD_0LE---_0RA1LB_0RG0RF_1LG1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_10 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_0RB1RA_1RA0LF_1RB0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_0LB1LA_1LA0RF_1LB0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_11 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1RB1RA_1RA0LF_1RB0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1LB1LA_1LA0RF_1LB0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_12 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA0LD_1LC0LF_0RA0RF_0LB0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RA0RD_1RC0RF_0LA0LF_0RB0RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_13 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LG1LD_1LE0LA_1LA1RE_0RE1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0RG1RD_1RE0RA_1RA1LE_0LE1LB_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_14 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RA0LD_1RE1LF_1LD0RD_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1LA0RD_1LE1RF_1RD0LD_1LG1RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_15 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LA0LD_1RE1LA_0LA0RD_1RG1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RA0RD_1LE1RA_0RA0LD_1LG1LE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_16 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1RG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1LG---_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_17 : ~halts (TM_from_str "1RB1LC_1RC---_0LD1RF_1LG1RE_1LA1RA_0RD0RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_0RD1LF_1RG1LE_1RA1LA_0LD0LC_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_18 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RE1RB_1RG1RF_---0RB_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RC_1LE1LB_1LG1LF_---0LB_1RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_19 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LA0LD_1LC1LG_---0RF_0RD1RF_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1RA0RD_1RC1RG_---0LF_0LD1LF_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3590_20 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD1LC_1RE0RE_1LA1RD_0LG0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1RD1RC_1LE0LE_1RA1LD_0RG0RB_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_21 : ~halts (TM_from_str "1RB1LC_1RC1LG_0LD0RG_---1LE_1LB1LF_0RG0LB_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RG_0RD0LG_---1RE_1RB1RF_0LG0RB_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_22 : ~halts (TM_from_str "1RB1LC_1RC1LG_0LD1RF_1LE1LA_1RC0RB_0RE---_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RG_0RD1LF_1RE1RA_1LC0LB_0LE---_0RG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_23 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0RB_1LF1LE_0LF0LD_1RG1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0LB_1RF1RE_0RF0RD_1LG1RA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3590_24 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LC0LF_---1RB_0RA1RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RC0RF_---1LB_0LA1LG_1RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
