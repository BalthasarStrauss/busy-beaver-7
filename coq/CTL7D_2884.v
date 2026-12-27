(* CTL7D_2884.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2884) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_00 : ~halts (TM_from_str "1RB---_1RC0LB_1RD1LF_1RE1RA_0LC0RF_0RB1LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD1RF_1LE1LA_0RC0LF_0LB1RG_0RE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_01 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RG_0LE0RF_1LB1RE_0RB1RA_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LG_0RE0LF_1RB1LE_0LB1LA_0LC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_02 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RG_1RE0LE_1LB0LF_1LE1RB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LG_1LE0RE_1RB0RF_1RE1LB_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_03 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RA_0LE0RB_0RG1LF_1LE0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LA_0RE0LB_0LG1RF_1RE0RG_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RD_0RE1LD_1RA1RF_1LB0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LD_0LE1RD_1LA1LF_1RB0RG_0RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_05 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RB_1RE1RE_1LF1LG_1LB0LE_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LB_1LE1LE_1RF1RG_1RB0RE_0RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_06 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_1LE0LD_0LF0LE_0LG1RC_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_1RE0RD_0RF0RE_0RG1LC_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2884_07 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1LB_1LF1LC_1RG0LC_1RB1LA_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD1RB_1RF1RC_1LG0RC_1LB1RA_0LF0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_08 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LC_0LC0LE_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1RB_1LF0RC_0RC0RE_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2884_09 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RC_1LE1RG_1LB0LF_1LE0LG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0LC_1RE1LG_1RB0RF_1RE0RG_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_10 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RA_0RA1LE_0LC0LF_1RC0LC_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LA_0LA1RE_0RC0RF_1LC0RC_1RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_11 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RB_1LE1RG_1LF0LE_0LA1LD_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LB_1RE1LG_1RF0RE_0RA1RD_1LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_12 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0RD_1RE1RF_1LF1RA_0RG0LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1LD0LD_1LE1LF_1RF1LA_0LG0RG_1LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_13 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0RD_1LE1RA_0RG0LF_1RE0LE_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0LD_1RE1LA_0LG0RF_1LE0RE_0RC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_14 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_0LE0LC_0RF0LD_1RG0RA_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_0RE0RC_0LF0RD_1LG0LA_1LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_15 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_0RD0LD_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_0LD0RD_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_16 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LB_0RC0LE_0RA0LC_0RG0RE_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RB_0LC0RE_0LA0RC_0LG0LE_0RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_17 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_0LG1LE_1LB0LA_1LD0RC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_0RG1RE_1RB0RA_1RD0LC_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2884_18 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LB1LA_0RC1RE_1RF---_1RG0RA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RD_1RB1RA_0LC1LE_1LF---_1LG0LA_0LC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_19 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LD1LC_1LA0LB_1RD1RF_1RG0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1RD1RC_1RA0RB_1LD1LF_1LG0LE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_20 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LA1LB_0LE1RC_0RB0RF_1RE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LD_1RA1RB_0RE1LC_0LB0LF_1LE0LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_21 : ~halts (TM_from_str "1RB0LA_0RC0LA_1RD1RG_0RE1RE_1LF1RC_1LB---_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RA_1LD1LG_0LE1LE_1RF1LC_1RB---_0LE0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_22 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0RF_1LE0LE_1RB0LD_0RG1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0LF_1RE0RE_1LB0RD_0LG1RA_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_23 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD0LE_0LE0RG_1LC1LF_1LC---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD0RE_0RE0LG_1RC1RF_1RC---_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2884_24 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RA1RD_1RF1LE_1LB1LD_---1RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LA1LD_1LF1RE_1RB1RD_---1LG_1RE0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
