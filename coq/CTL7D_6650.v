(* CTL7D_6650.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6650) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_00 : ~halts (TM_from_str "1RB1LG_0LC0LG_1LF0RD_1LE0RC_0LC0LA_1RD0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RG_1RF0LD_1RE0LC_0RC0RA_1LD0RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_01 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RE1LA_1RE---_1RF0LC_1LC0RF_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_1LE1RA_1LE---_1LF0RC_1RC0LF_0RF0RF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6650_02 : ~halts (TM_from_str "1RB1LG_1LC---_1RA0LD_1LE0RF_1RF0LE_0LA0RD_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LA0RD_1RE0LF_1LF0RE_0RA0LD_0LG0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_03 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RD0LC_0LE0RB_1RF1LA_1LF0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LD0RC_0RE0LB_1LF1RA_1RF0RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RE0LD_1LA0LC_1LF0RB_0LB0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1LE0RD_1RA0RC_1RF0LB_0RB0LC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6650_05 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD1RB_0LF1LE_---1LF_0LA0RC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD1LB_0RF1RE_---1RF_0RA0LC_1LF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_06 : ~halts (TM_from_str "1RB1RA_1LC0LG_1RF1LD_0RA1LE_0LB0RD_---0RC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_1LF1RD_0LA1RE_0RB0LD_---0LC_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_07 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RF_1RC0LE_1RB0LD_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LF_1LC0RE_1LB0RD_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_08 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RF_1RC0LE_1RD0LD_1RG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LF_1LC0RE_1LD0RD_1LG---_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_09 : ~halts (TM_from_str "1RB1RC_0LA0LG_1LD---_1LB1RE_1RF0RE_1RD1RA_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RG_1RD---_1RB1LE_1LF0LE_1LD1LA_1RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_10 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LD_0LE1RF_0RF1LE_0RA1LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RD_0RE1LF_0LF1RE_0LA1RG_0RE0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6650_11 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_0LE1RG_0RA0LF_1LE1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_0RE1LG_0LA0RF_1RE1RF_0LA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_12 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD1RA_0LE1LF_1RB1LE_1RG1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1RD1LA_0RE1RF_1LB1RE_1LG1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_13 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD0LD_1LA1LC_---0RF_0LA0RG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LE_1RD0RD_1RA1RC_---0LF_0RA0LG_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_14 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_---1LE_1LA0LB_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_---1RE_1RA0RB_1RB0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_15 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RD0LA_1LE1RA_1LF0LA_1LA0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_0LD0RA_1RE1LA_1RF0RA_1RA0RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_16 : ~halts (TM_from_str "1RB1RD_0LC0RF_0RD0LD_1LE1LE_1LA0LB_0RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_0LD0RD_1RE1RE_1RA0RB_0LA0LG_1LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_17 : ~halts (TM_from_str "1RB1RD_1LC0LF_---1RD_0RF1LE_1RA0RB_1LG0RE_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_---1LD_0LF1RE_1LA0LB_1RG0LE_1RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_18 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_1RD1RE_1LF0LB_1LA0LE_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_---0RD_1LD1LE_1RF0RB_1RA0RE_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6650_19 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RD0LD_1LC1LE_1RA0RC_1LG0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_0LD0RD_1RC1RE_1LA0LC_1RG0LG_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_20 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LB1LD_0RB0RA_1RF---_1RG0RB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RB1RD_0LB0LA_1LF---_1LG0LB_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_21 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB0LB_0LE1LE_1RF0RC_1LC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RB0RB_0RE1RE_1LF0LC_1RC1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_22 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD0LA_1RA1LE_1RF0LB_---0RD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_1RD0RA_1LA1RE_1LF0RB_---0LD_1RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_23 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_0LF0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_0RF0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6650_24 : ~halts (TM_from_str "1RB1RF_1LC0LA_---0LD_1LE0RG_1LA1LG_0RD0LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_---0RD_1RE0LG_1RA1RG_0LD0RB_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
