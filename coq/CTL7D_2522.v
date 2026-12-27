(* CTL7D_2522.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2522) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA1RD_0RB0LD_---0RF_1RD1RG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA1LD_0LB0RD_---0LF_1LD1LG_1LF1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2522_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RB1LD_1RC0LE_1RC1RF_1RA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LB1RD_1LC0RE_1LC1LF_1LA0LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_02 : ~halts (TM_from_str "1RB0LA_1RC0LA_1RD0RG_1LE1RF_0LE1LB_0RF0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_1LD0LG_1RE1LF_0RE1RB_0LF0LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_03 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RE_1RE1LA_0RF1RA_1RB0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LE_1LE1RA_0LF1LA_1LB0LG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2522_04 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD1LF_1LE1LD_1RB1RA_---1RG_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD1RF_1RE1RD_1LB1LA_---1LG_0RE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_05 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RE_---1LA_0RG1RA_1RE1LA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LE_---1RA_0LG1LA_1LE1RA_1LB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_06 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LB0RE_0RA0LB_1RF0RA_1LD1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RB0LE_0LA0RB_1LF0LA_1RD1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2522_07 : ~halts (TM_from_str "1RB0LA_1RC1LE_1RD1RF_1LB1RF_1RA1LE_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1LD1LF_1RB1LF_1LA1RE_---0LG_0LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_08 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LD1RA_---0RE_0RF1LA_1LF1RG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_0RD1LA_---0LE_0LF1RA_1RF1LG_1RG1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_0RD0RG_1LE0RE_0LF0LE_0RA1LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_0LD0LG_1RE0LE_0RF0RE_0LA1RF_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2522_10 : ~halts (TM_from_str "1RB0LB_0LC1LE_0RF0LD_1LA1RC_1LG1RC_1LC1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RE_0LF0RD_1RA1LC_1RG1LC_1RC1LF_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2522_11 : ~halts (TM_from_str "1RB0LB_0LC1RG_---1LD_1RE1LF_1RD1RA_0LA1LF_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LG_---1RD_1LE1RF_1LD1LA_0RA1RF_0LD1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_12 : ~halts (TM_from_str "1RB0LB_0RC---_1LC1LD_0RE0LF_1RG1LF_0LD0LA_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_1RC1RD_0LE0RF_1LG1RF_0RD0RA_1LF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_13 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD0LG_1RE0LF_1RC0RD_---1LB_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD0RG_1LE0RF_1LC0LD_---1RB_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_14 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD0LC_1LE0RF_0LF1LD_0LA1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD0RC_1RE0LF_0RF1RD_0RA1LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_15 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LC1LD_0LE0LA_0RA0LG_1RD0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1RC1RD_0RE0RA_0LA0RG_1LD0LF_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_16 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD0LD_1RE0LG_1LF0LA_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD0RD_1LE0RG_1RF0RA_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_17 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_0RA0LA_0LD1RF_1RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_0LA0RA_0RD1LF_1LG1LD_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_18 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA1LF_0RA0RC_1LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA1RF_0LA0LC_1RC1RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_19 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RB1LD_1LE1LF_1RD0LG_0RA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LB1RD_1RE1RF_1LD0RG_0LA0RF_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_20 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA0LD_1LC0LF_0RC0RA_1LD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LA0RD_1RC0RF_0LC0LA_1RD0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_21 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LD1LC_1RE0LD_1LA0RF_1LE0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1RD1RC_1LE0RD_1RA0LF_1RE0LC_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_22 : ~halts (TM_from_str "1RB0LB_1RC0LE_0LD0LC_1LD1LA_1LA1RF_0RG---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_0RD0RC_1RD1RA_1RA1LF_0LG---_1LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_23 : ~halts (TM_from_str "1RB0LB_1RC0RD_0RD0LA_1RE1LD_1LF0RF_1RG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_0LD0RA_1LE1RD_1RF0LF_1LG0RD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2522_24 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0LE_1RE0LA_1RC0RF_1RD1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0RE_1LE0RA_1LC0LF_1LD1LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
