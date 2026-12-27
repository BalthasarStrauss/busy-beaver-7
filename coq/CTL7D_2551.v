(* CTL7D_2551.v — 19 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2551) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2551_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_1LE---_1LF1RF_1LC1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA0RD_1RE---_1RF1LF_1RC1RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2551_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA1LD_1RE---_---0LF_1LC1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA1RD_1LE---_---0RF_1RC1RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_02 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_0LC1LC_0RC1RF_1LD0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LE0RD_0RC1RC_0LC1LF_1RD0LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2551_03 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE1LD_1RB0LF_0RB1RF_1RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LE1RD_1LB0RF_0LB1LF_1LA0RF_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2551_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_0RE0LC_1LC1RF_1RA0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LE0RD_0LE0RC_1RC1LF_1LA0RB_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1LE1LA_0LF0LB_0RA0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LF0RD_1RE1RA_0RF0RB_0LA0LC_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1LA0LA_1RA0RF_0RC0LE_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1RA0RA_1LA0LF_0LC0RE_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_07 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_1RB0LA_0RF1RA_0LB1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_1LB0RA_0LF1LA_0RB1LF_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2551_08 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RG1LD_0RE0LC_1RF1LE_---1RA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LG1RD_0LE0RC_1LF1RE_---1LA_1RE1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_09 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RA0LD_1RE0LF_0RC---_0LB1LC_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LA0RD_1LE0RF_0LC---_0RB1RC_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2551_10 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RE0LD_0LB0LD_0RB0RF_0RA1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1LE0RD_0RB0RD_0LB0LF_0LA1RA_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_11 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RA_1LB0LC_1RF0LF_1RD1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LA_1RB0RC_1LF0RF_1LD1RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_12 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD---_0LE1LE_1RB1LF_1RG0RG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD---_0RE1RE_1LB1RF_1LG0LG_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_13 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD---_1RC1LE_1RB0LF_1LE0LE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD---_1LC1RE_1LB0RF_1RE0RE_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_14 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD0LG_1LD1LE_1RD0LF_1RA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_0RD0RG_1RD1RE_1LD0RF_1LA1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_15 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RC_0LG1LE_1LA0LF_1RA---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0LC_0RG1RE_1RA0RF_1LA---_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_16 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RE_1LF1LC_---0RD_0RA0LD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD1LE_1RF1RC_---0LD_0LA0RD_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_17 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0LF_0RB1LD_1RA1LC_---1LE_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD0RF_0LB1RD_1LA1RC_---1RE_1LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2551_18 : ~halts (TM_from_str "1RB1RG_1RC0RG_0LD0RD_1RF0LE_1LD1LE_0RA0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_0RD0LD_1LF0RE_1RD1RE_0LA0LB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
