(* CTL7D_6693.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6693) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1LB0RA_0RG0RD_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1RB0LA_0LG0LD_0RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_01 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LF_1LE0LD_0RF0LD_1LG1RA_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RF_1RE0RD_0LF0RD_1RG1LA_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_02 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LC_0RE0RB_0RG0LF_1LE1LD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RC_0LE0LB_0LG0RF_1RE1RD_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6693_03 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_1LB1RC_1RD1RF_1LC1RA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RG_1RB1LC_1LD1LF_1RC1LA_0RF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6693_04 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RG_1LB0LF_0LD0LF_1LE1RB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0LG_1RB0RF_0RD0RF_1RE1LB_1LF1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_05 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_0LE0RD_1LF0LE_0RG0LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RG_0RE0LD_1RF0RE_0LG0RE_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_06 : ~halts (TM_from_str "1RB---_1LB1LC_1RC1LD_0RF1RE_1RA0RD_1LF0LG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1LC1RD_0LF1LE_1LA0LD_1RF0RG_0RC1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6693_07 : ~halts (TM_from_str "1RB---_1LC1RA_0LF0RD_0RE0LE_1RF1RD_1LG0LB_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0RF0LD_0LE0RE_1LF1LD_1RG0RB_1RE0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6693_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_1LE0LB_1RB0RD_0RG0RE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_1RE0RB_1LB0LD_0LG0LE_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6693_09 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LD0LE_0LF1RD_0RA1RB_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LG_1RD0RE_0RF1LD_0LA1LB_1LF1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_10 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RE_0RB1LB_1LF0RG_1LA0LC_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LE_0LB1RB_1RF0LG_1RA0RC_0RB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_11 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LF_1RF0LE_1LD0LB_1LE0LG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB0RF_1LF0RE_1RD0RB_1RE0RG_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_1RA0RC_1LF0LG_1RE0LE_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RE_1LA0LC_1RF0RG_1LE0RE_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_13 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LF_0RC0RE_1LD1RA_1LG1LD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RF_0LC0LE_1RD1LA_1RG1RD_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_14 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RF1LE_1LB0RC_1LG0RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LF1RE_1RB0LC_1RG0LA_1RB0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_15 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RF1LE_1RC0RC_1LG0RA_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LF1RE_1LC0LC_1RG0LA_1RE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_16 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_0RA1LC_0LE0RA_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_0LA1RC_0RE0LA_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_17 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RG0LE_---1LF_1LB0LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LG0RE_---1RF_1RB0RC_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_18 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RG0LE_1LB1LF_1LB0LC_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LG0RE_1RB1RF_1RB0RC_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_19 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0LF_1RE1LG_0RF0LD_1LC0RA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0LD0RF_1LE1RG_0LF0RD_1RC0LA_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_20 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LE_0LE0RD_1LF0RA_1LB0LF_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RE_0RE0LD_1RF0LA_1RB0RF_0LE0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_21 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD0RA_1LB---_0LF1LB_1LC1LG_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD0LA_1RB---_0RF1RB_1RC1RG_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6693_22 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE0LD_0LC1LE_1RA1RA_1RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE0RD_0RC1RE_1LA1LA_1LG---_0LB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6693_23 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LF0LD_1LA0LG_0RE0RB_0LD---_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RF0RD_1RA0RG_0LE0LB_0RD---_1LE0RF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6693_24 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RE0LD_1LC1RD_0RG1RA_1RE1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0LE0RD_1RC1LD_0LG1LA_1LE1RA_1RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
