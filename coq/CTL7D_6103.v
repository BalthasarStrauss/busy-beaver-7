(* CTL7D_6103.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6103) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_00 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LG_1RE0RE_1LF0RD_1LC0LD_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RG_1LE0LE_1RF0LD_1RC0RD_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_01 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RE_0RB0LG_1LF1RC_1RG0LE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LE_0LB0RG_1RF1LC_1LG0RE_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_02 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LB0LD_0RF0RF_1LE0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1RD_1RB0RD_0LF0LF_1RE0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_03 : ~halts (TM_from_str "1RB---_1LC0RD_0LF1RB_0RE0RG_1LB---_0LC1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RF1LB_0LE0LG_1RB---_0RC1LA_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_04 : ~halts (TM_from_str "1RB---_1LC0RE_0LC0RD_0LA1RE_0RB0RF_1LG1LA_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RC0LD_0RA1LE_0LB0LF_1RG1RA_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_05 : ~halts (TM_from_str "1RB---_1LC0RG_0LF0RD_1LF0RE_1RD1RE_1LA0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RF0LD_1RF0LE_1LD1LE_1RA0RG_1RB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_06 : ~halts (TM_from_str "1RB---_1LC1LD_1LA1LB_1LF0RE_0LA1RD_0RG0LD_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RA1RB_1RF0LE_0RA1LD_0LG0RD_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_07 : ~halts (TM_from_str "1RB---_1LC1LF_0LG0LD_1RE0RA_1RF0RE_1LB1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RG0RD_1LE0LA_1LF0LE_1RB1LE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_08 : ~halts (TM_from_str "1RB---_1LC1LG_0LB1RD_0RF0RE_1LB0RD_1LE0RB_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RB1LD_0LF0LE_1RB0LD_1RE0LB_0RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_09 : ~halts (TM_from_str "1RB---_1LC1LG_0RE0RD_1RA0LB_1RF1RC_1LD1RE_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0LE0LD_1LA0RB_1LF1LC_1RD1LE_0LG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_10 : ~halts (TM_from_str "1RB---_1LC1LG_1LF0RD_1LE1RD_0LA1LB_1RE0RC_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RF0LD_1RE1LD_0RA1RB_1LE0LC_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_11 : ~halts (TM_from_str "1RB---_1LC1RC_0LF0RD_1RA1RE_1LF0RE_1LG0LD_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RF0LD_1LA1LE_1RF0LE_1RG0RD_1RC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_12 : ~halts (TM_from_str "1RB---_1LC1RF_1LG1LD_0LE1LA_0RA1RC_1LB0RF_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RG1RD_0RE1RA_0LA1LC_1RB0LF_0RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_13 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1LF1LB_0LD0RA_0RE0LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LG_1RF1RB_0RD0LA_0LE0RG_1LC1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_14 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0LC_0LE0RB_1LF1LG_1LC1LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0RC_0RE0LB_1RF1RG_1RC1RG_0RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_15 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_1LE0LB_1RF1LG_1RA1RC_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LB_1RE0RB_1LF1RG_1LA1LC_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_16 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RE_1LA1RC_1LF0RE_1LG1LC_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LE_1RA1LC_1RF0LE_1RG1RC_0RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_17 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RD_1LD0RB_0RF0RC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LD_1RD0LB_0LF0LC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_18 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RA_0LC0LE_1RF1RE_1LG0RB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD1LA_0RC0RE_1LF1LE_1RG0LB_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_19 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_1LE0RB_1LG0LF_1LA0RF_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LC_1RE0LB_1RG0RF_1RA0LF_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6103_20 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RG_1LE1RA_1LF1RE_1LB0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD0LG_1RE1LA_1RF1LE_1RB0RF_1LG0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_21 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RE_1LE1RE_0LB0RE_1LG1LD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LE_1RE1LE_0RB0LE_1RG1RD_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_22 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LB_1LE0LF_0RB0LD_1LG0RB_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RB_1RE0RF_0LB0RD_1RG0LB_0LE0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_23 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RC_0LB1LE_0LD0LF_1LA1LG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LC_0RB1RE_0RD0RF_1RA1RG_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6103_24 : ~halts (TM_from_str "1RB---_1RC1RD_1LC0RB_1LE1RG_0RC0LF_0LD0LF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RC0LB_1RE1LG_0LC0RF_0RD0RF_0RG1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
