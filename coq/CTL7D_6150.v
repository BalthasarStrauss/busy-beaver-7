(* CTL7D_6150.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6150) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LG0LD_1LE1LA_1RF0LB_0RB0RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RG0RD_1RE1RA_1LF0RB_0LB0LE_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6150_01 : ~halts (TM_from_str "1RB---_0LC1LB_1LE1RD_1RC0LB_1RF1LC_1RA0RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RE1LD_1LC0RB_1LF1RC_1LA0LG_0LD0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LB0RD_0RE0LB_1RC0LG_0LF0RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RB0LD_0LE0RB_1LC0RG_0RF0LA_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6150_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LB1RD_0RE0LB_1RC0RA_1LB1LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RB1LD_0LE0RB_1LC0LA_1RB1RG_1LF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_04 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LD_0RB1LF_1RC0RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LF_0RE0RD_0LB1RF_1LC0LG_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_05 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1LE_1LD0RE_1LB1LF_0LF1RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1RE_1RD0LE_1RB1RF_0RF1LA_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_06 : ~halts (TM_from_str "1RB---_0RC1LE_1LD---_0LD1RA_1LF0RF_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD---_0RD1LA_1RF0LF_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_07 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LA_0RB0RD_1LF0RG_0LC1RG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1RA_0LB0LD_1RF0LG_0RC1LG_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_08 : ~halts (TM_from_str "1RB---_1LC0RD_1LF1LA_0RE0RD_0RF0LF_0LB0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RF1RA_0LE0LD_0LF0RF_0RB0LG_0LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LC1RD_0LE0RE_1LE1LA_0RG0RB_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RC1LD_0RE0LE_1RE1RA_0LG0LB_1RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_10 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1LD_1LA0LE_1LC0RC_0LF1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RF1RD_1RA0RE_1RC0LC_0RF1LG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_11 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0RE0LB_1RA0RB_0RB1RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0LE0RB_1LA0LB_0LB1LG_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_12 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1LE_1LB1RF_0RF0LB_1RD0RG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD1RE_1RB1LF_0LF0RB_1LD0LG_0RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_13 : ~halts (TM_from_str "1RB---_1RC0RB_1LC1LD_1LF0RE_1RB1LE_0LG0RB_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RC1RD_1RF0LE_1LB1RE_0RG0LB_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_14 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1LE_0RE1RA_0RF1LB_1LG0RB_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0LD1RE_0LE1LA_0LF1RB_1RG0LB_0RG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_15 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RB_1LE1RD_0RC0LF_1LG1LA_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LB_1RE1LD_0LC0RF_1RG1RA_1LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_16 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF0LD_1LA1LG_1RF---_0RB1RG_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF0RD_1RA1RG_1LF---_0LB1LG_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_17 : ~halts (TM_from_str "1RB0LB_0RC0RF_1RD0RG_0LE---_1LB1LE_1RG1LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1LD0LG_0RE---_1RB1RE_1LG1RD_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_18 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE1LG_0RB0LF_1LA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE1RG_0LB0RF_1RA---_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_19 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RC_1LE0LF_0RB0LF_1LA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LC_1RE0RF_0LB0RF_1RA1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_20 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LE_1LE0LF_0RB0LF_1LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RE_1RE0RF_0LB0RF_1RA0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_21 : ~halts (TM_from_str "1RB0LC_0RC1LE_0LD0RA_1LB0LF_0RD1RC_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_0RD0LA_1RB0RF_0LD1LC_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_22 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB---_0RE0RB_1RF0LF_1LF1LG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB---_0LE0LB_1LF0RF_1RF1RG_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_23 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1RG_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_0LE1LG_0LE1LF_1RG1LB_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6150_24 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RD0LD_0RB1LA_1RA0RF_1LD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LD0RD_0LB1RA_1LA0LF_1RD0LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
