(* CTL7D_1573.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1573) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RE0LD_1RC0LF_0RA1RA_1LE1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LE0RD_1LC0RF_0LA1LA_1RE1RD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_01 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RE0LD_1RC0LF_0RA1RA_1LE1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LE0RD_1LC0RF_0LA1LA_1RE1RD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_02 : ~halts (TM_from_str "1RB1RD_1RC---_0LA0LG_1LE0RF_1LC0LD_1RG1RE_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA0RG_1RE0LF_1RC0RD_1LG1LE_0LD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_03 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1RG_1LE1LF_0LF0LD_1LG0LE_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA1LG_1RE1RF_0RF0RD_1RG0RE_0LC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_04 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LG_0RF1RE_1LF0RA_1RD1LC_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RD0RG_0LF1LE_1RF0LA_1LD1RC_0RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_05 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LF_1RE0LG_0LC1RA_0LG1LF_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD0RF_1LE0RG_0RC1LA_0RG1RF_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_06 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LG_1LE0RE_1RA1LF_1RC1LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD0RG_1RE0LE_1LA1RF_1LC1RG_1RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_07 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LG_1LE0RE_1RA1LF_1RC1LG_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD0RG_1RE0LE_1LA1RF_1LC1RG_1LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_08 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0RG_1LE0LE_0LF0LA_0RB1LD_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD0LG_1RE0RE_0RF0RA_0LB1RD_1LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_09 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RG_1LD0LE_0LF0LA_1RF1RB_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD1LG_1RD0RE_0RF0RA_1LF1LB_0LC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_10 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0LD_0RG0LE_1RB1LF_1LD0LA_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD0RD_0LG0RE_1LB1RF_1RD0RA_0LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_11 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RE_0LG1LC_0LA0RF_0RB1RE_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD0LE_0RG1RC_0RA0LF_0LB1LE_1LB0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_12 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RE_1LE0LA_0LG0RF_1RG0LC_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD0LE_1RE0RA_0RG0LF_1LG0RC_1LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_13 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RG_0LE0RA_1LF0RC_0RC0LF_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD0LG_0RE0LA_1RF0LC_0LC0RF_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_14 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RG_1LG1LE_1LA0LF_1LG0LD_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD0LG_1RG1RE_1RA0RF_1RG0RD_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_15 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1LF_1RA0RE_0RC0LF_0LG1RE_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD1RF_1LA0LE_0LC0RF_0RG1LE_1RD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_16 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1RC_0RG0LE_1LF0LB_0LC0RC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD1LC_0LG0RE_1RF0RB_0RC0LC_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_17 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0RE_1RA1LC_0LA0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RF_1RE0LE_1LA1RC_0RA0RG_1LD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_18 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LG_0LE0RF_1LF1RE_1RA1LC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RG_0RE0LF_1RF1LE_1LA1RC_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_19 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LG_1LE0RE_1RA1LF_1RD0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RG_1RE0LE_1LA1RF_1LD0RG_0RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_20 : ~halts (TM_from_str "1RB1RD_1RC---_1RD1RG_1LE1RF_0RE1LF_0LA0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD1LG_1RE1LF_0LE1RF_0RA0RE_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_21 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LA0LD_0LE1LC_0LA1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RA0RD_0RE1RC_0RA1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_22 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LA0LD_0LE1LC_0LA1RF_0RE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RA0RD_0RE1RC_0RA1LF_0LE0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_23 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LA0LD_0LE1LC_0LA1RF_0RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RA0RD_0RE1RC_0RA1LF_0LE0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1573_24 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
