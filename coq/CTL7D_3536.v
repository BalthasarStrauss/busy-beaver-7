(* CTL7D_3536.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3536) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_00 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RD1LA_0RE0LF_1LF0RA_1LG---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1LD1RA_0LE0RF_1RF0LA_1RG---_0RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_01 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RE_1RE1RC_0LA1LE_0LG1LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LE_1LE1LC_0RA1RE_0RG1RG_1LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_02 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_1RE1RA_1LA0LE_1RB0LG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RA_1LE1LA_1RA0RE_1LB0RG_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_03 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0LA_1LE0RB_1RG1LB_---1RE_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0RA_1RE0LB_1LG1RB_---1LE_0RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_04 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RD_1LE0RG_1LA0LE_0LA---_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LD_1RE0LG_1RA0RE_0RA---_0LG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_05 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0LG_1LE1RG_1LA1LA_1LA1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0RG_1RE1LG_1RA1RA_1RA1RC_0LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_06 : ~halts (TM_from_str "1RB0LF_0RC0RD_0RD1RD_1RE1RG_0LA0RA_1LA1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_0LD1LD_1LE1LG_0RA0LA_1RA1RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_07 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RC_0RE0RG_1LF---_1LC0LC_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LC_0LE0LG_1RF---_1RC0RC_1LB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_08 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD0LA_1LD1LA_---1LB_1LG0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0LD0RA_1RD1RA_---1RB_1RG0RG_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_09 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD0RA_1RE---_1LF1RB_1LG0LF_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0LD0LA_1LE---_1RF1LB_1RG0RF_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_10 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LC1LD_1LA0LD_0RB1LA_0LG1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RC1RD_1RA0RD_0LB1RA_0RG1RA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_11 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LC1RD_0RE0RF_1LF---_1LG0LA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0RC1LD_0LE0LF_1RF---_1RG0RA_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_12 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD---_1LE1LD_1RE1RF_1RG1LA_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD---_1RE1RD_1LE1LF_1LG1RA_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_13 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD1LG_1RE1RG_1LB---_1RB1LC_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD1RG_1LE1LG_1RB---_1LB1RC_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_14 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD---_0RE1LD_1LF1RB_1LA0LA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD---_0LE1RD_1RF1LB_1RA0RA_1LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_15 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RG_1RE---_0LA0RA_1LA1LF_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LG_1LE---_0RA0LA_1RA1RF_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_16 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LD---_0RD1RE_1LF0RB_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_1RD---_0LD1LE_1RF0LB_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_17 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1RB_1LB---_1LA0LA_0RE0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD1LB_1RB---_1RA0RA_0LE0RG_1RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3536_18 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD1RG_1RE0RA_0LF0RC_1LD0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1LD1LG_1LE0LA_0RF0LC_1RD0RC_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3536_19 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RF_1LE0LF_1RA0RB_1LA1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LF_1RE0RF_1LA0LB_1RA1LG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_20 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD---_0RE1LF_1LE0RD_0LG1LF_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD---_0LE1RF_1RE0LD_0RG1RF_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_21 : ~halts (TM_from_str "1RB0LF_1LC0LC_0RD1RC_1LE0RE_0LF1RG_1RA0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RC_0LD1LC_1RE0LE_0RF1LG_1LA0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_22 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LD0LC_1RE0RB_1RD1RB_1LG---_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0RD0RC_1LE0LB_1LD1LB_1RG---_1RC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_23 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LA_1RE0LD_0LC1RG_0LD1LC_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_---1RA_1LE0RD_0RC1LG_0RD1RC_1LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3536_24 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_0RF---_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1RA_0LB1RA_0LF---_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
