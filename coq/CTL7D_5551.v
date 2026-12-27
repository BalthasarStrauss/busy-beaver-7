(* CTL7D_5551.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5551) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_00 : ~halts (TM_from_str "1RB1LE_0LC1LF_---0RD_1RE0LF_1LB0RG_0LA0RD_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_---0LD_1LE0RF_1RB0LG_0RA0LD_1LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_0LF1LD_0LG0LD_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_0RF1RD_0RG0RD_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RC_0LA1LF_0RF1LG_1LB0RE_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LC_0RA1RF_0LF1RG_1RB0LE_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_1LB0LC_0LB1RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_1RB0RC_0RB1LG_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA1RC_0LB0LG_0RC0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA1LC_0RB0RG_0LC0LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5551_05 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RB_1LC1RC_0LG1LF_1RC---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0LB_1RC1LC_0RG1RF_1LC---_0RD0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_06 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RC_0RF0RC_1LC1LF_0LG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA1LC_0LF0LC_1RC1RF_0RG0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_07 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RB_0LD1RE_0RF0LG_---1RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LB_0RD1LE_0LF0RG_---1LC_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RF_1LA0RA_0LC0LG_0RC0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LF_1RA0LA_0RC0RG_0LC0RD_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_09 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RE_0LA---_1LF0RB_0LG0LD_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LE_0RA---_1RF0LB_0RG0RD_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_10 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD0RF_1LA0LG_0LC---_0RA1LC_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD0LF_1RA0RG_0RC---_0LA1RC_1RB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_11 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RA_1LE1LD_1LF0LA_---0RE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0RD1LA_1RE1RD_1RF0RA_---0LE_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_12 : ~halts (TM_from_str "1RB1LE_1LC0LB_1RG0LD_0RE1LA_0RF---_1RC0LD_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1LG0RD_0LE1RA_0LF---_1LC0RD_1RB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA0LE_0LF0RG_0LC1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0LB0RD_1RA0RE_0RF0LG_0RC1LC_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LG1RD_1LA1RD_0RB1LF_1LB0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0RG1LD_1RA1LD_0LB1RF_1RB0RA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_15 : ~halts (TM_from_str "1RB1LE_1LC1LA_0LC1RD_1RE0RD_0RB0RF_0RG0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_0RC1LD_1LE0LD_0LB0LF_0LG0LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_16 : ~halts (TM_from_str "1RB1LE_1LC1LD_---0LD_1RE0LG_0RF1RE_0LB1RA_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RD_---0RD_1LE0RG_0LF1LE_0RB1LA_1RB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_17 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LF1LD_0RB0LA_0LG1LC_0RB---_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RF1RD_0LB0RA_0RG1RC_0LB---_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5551_18 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RD_1LF0RA_0LD1LG_1LA0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LD_1RF0LA_0RD1RG_1RA0RC_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_19 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD---_1LD0RE_1LF0RG_0LF1RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD---_1RD0LE_1RF0LG_0RF1LA_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_20 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_---0LA_1LF0LD_1LB0RG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LB_---0RA_1RF0RD_1RB0LG_0RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5551_21 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LE_1LA0RC_1LA1LD_0LA1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0RE_1RA0LC_1RA1RD_0RA1LG_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_22 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD1RA_1LA1LE_0RF0LE_1LD0RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD1LA_1RA1RE_0LF0RE_1RD0LF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_23 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RB_0LD1LA_---0LF_1LG1LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1LD0LB_0RD1RA_---0RF_1RG1RF_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5551_24 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LE0RD_0RC1RD_1LA0RA_0LC0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RD_1RE0LD_0LC1LD_1RA0LA_0RC0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
