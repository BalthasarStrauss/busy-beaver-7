(* CTL7D_3864.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3864) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_00 : ~halts (TM_from_str "1RB0LG_1LC0LB_0RD1LA_1LE1RD_---0LF_1RC1RB_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RB_0LD1RA_1RE1LD_---0RF_1LC1LB_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_01 : ~halts (TM_from_str "1RB0LG_1LC0LF_---1LD_0RE0LF_1LD1RE_1LA1RD_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_---1RD_0LE0RF_1RD1LE_1RA1LD_0RD1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_02 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RB1LD_0LE0LB_0RA1LA_1LC1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1LB1RD_0RE0RB_0LA1RA_1RC1LE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_0RA0LD_1LE1LC_0LF0LA_1RA---_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0LA0RD_1RE1RC_0RF0RA_1LA---_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RF0RD_1LE1RE_1LF1RC_---0LG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LF0LD_1RE1LE_1RF1LC_---0RG_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3864_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF0LD_1RA1LD_1LC0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF0RD_1LA1RD_1RC0LF_1LG1RF_---1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_1LE1LD_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1RD_1RE1RD_0LB1RA_1RA---_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RG1LD_1LA0LC_---1RF_0RA0RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LG1RD_1RA0RC_---1LF_0LA0LG_1RC1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE0LD_1LE1LD_1LA0LE_1RB0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0LE0RD_1RE1RD_1RA0RE_1LB0LC_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_09 : ~halts (TM_from_str "1RB0LG_1LC1LB_1LD0LC_1RE1RG_---0RF_1RA0LG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1RD0RC_1LE1LG_---0LF_1LA0RG_1LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_10 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RE0LD_1LA0LF_1LA0RF_0RE1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1LE0RD_1RA0RF_1RA0LF_0LE1RC_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_11 : ~halts (TM_from_str "1RB0LG_1LC1LD_---0LD_1RA0RE_1LF1RD_0LA1LB_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_---0RD_1LA0LE_1RF1LD_0RA1RB_1RE1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3864_12 : ~halts (TM_from_str "1RB0LG_1LC1RA_---0LD_1LE0RF_0LF1LD_1LA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_---0RD_1RE0LF_0RF1RD_1RA0RE_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_13 : ~halts (TM_from_str "1RB0LG_1LC1RB_---0LD_1LE1RF_1LA1LB_0RD0RA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---0RD_1RE1LF_1RA1RB_0LD0LA_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_1LA0LC_0RG0RF_0RC0LE_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_---1RD_1RA0RC_0LG0LF_0LC0RE_1LB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_15 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD0LB_0RA1RC_1RF---_0RG0LA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LD0RB_0LA1LC_1LF---_0LG0RA_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_16 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LE0LD_1RE0LD_1RE0RB_---1RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RE0RD_1LE0RD_1LE0LB_---1LA_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_17 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1RA_1LE0LA_1RF0LA_1RD0RE_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1LA_1RE0RA_1LF0RA_1LD0LE_0RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_18 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RF_0RC1LE_1LD0RC_1RA1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LF_0LC1RE_1RD0LC_1LA1RG_0RC0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_19 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RE_1LF0LC_0RC1LA_0LG0RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LE_1RF0RC_0LC1RA_0RG0LG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_20 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RE_1LF0RC_0RC1LA_1RE1LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LE_1RF0LC_0LC1RA_1LE1RF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_21 : ~halts (TM_from_str "1RB0LG_1RC0LA_0RD1RE_1LE0LF_0LD0LB_1RA1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0LD1LE_1RE0RF_0RD0RB_1LA1RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_22 : ~halts (TM_from_str "1RB0LG_1RC0LG_1LD0LF_1LE1LD_1RF0LC_---0RA_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_1RD0RF_1RE1RD_1LF0RC_---0LA_0LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_23 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0RG_0RE1LF_1LF---_1LG0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD0LG_0LE1RF_1RF---_1RG0RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3864_24 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0LD_1LE1RA_---0LF_1LG0LE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0RD_1RE1LA_---0RF_1RG0RE_1RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
