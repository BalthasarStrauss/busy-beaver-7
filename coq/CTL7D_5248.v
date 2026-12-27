(* CTL7D_5248.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5248) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_00 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LD0RA_0RE0LB_1RC1RF_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RD0LA_0LE0RB_1LC1LF_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_01 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0RF_0RB1LB_0LA0LC_0RE1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0LF_0LB1RB_0RA0RC_0LE1LG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_02 : ~halts (TM_from_str "1RB0LB_1RC1RD_0RD1LG_1LE0RA_1LF0LA_---0LE_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0LD1RG_1RE0LA_1RF0RA_---0RE_0RD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_03 : ~halts (TM_from_str "1RB0LC_0LA1LF_1RD0LG_1RE0RC_1LF0RC_0LC0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RF_1LD0RG_1LE0LC_1RF0LC_0RC0RB_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_04 : ~halts (TM_from_str "1RB0LC_0LB1LA_1LD0LD_1RE1LG_1LB0RF_1RE0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1RA_1RD0RD_1LE1RG_1RB0LF_1LE0LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_05 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD0LF_1RE1RA_1LF0RG_1LA0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1LD0RF_1LE1LA_1RF0LG_1RA0RC_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_06 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD0LF_1RE1RA_1LA0LD_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1LD0RF_1LE1LA_1RA0RD_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_07 : ~halts (TM_from_str "1RB0LC_1LA0LA_0RD1LG_1LE---_1RF1RA_1RA0RE_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RA_0LD1RG_1RE---_1LF1LA_1LA0LE_0RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5248_08 : ~halts (TM_from_str "1RB0LC_1LA1RC_1LA1LD_0LE0LD_1RE0RF_0RG---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1RA1RD_0RE0RD_1LE0LF_0LG---_0RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_1LE1LF_1RF0RA_1LA0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RG_1RE1RF_1LF0LA_1RA0LE_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_10 : ~halts (TM_from_str "1RB0LC_1LC0RD_0RE0LD_1LB1LG_1RB1RF_1LA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_0LE0RD_1RB1RG_1LB1LF_1RA1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_11 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF1LD_1LA---_1RF1RB_1LG1LB_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF1RD_1RA---_1LF1LB_1RG1RB_1LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1LE1LA_1RC0LG_0RG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1RE1RA_1LC0RG_0LG0RE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0LE1LC_1RF0RF_1RG1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA1RD_0RE1RC_1LF0LF_1LG1LB_---0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LA_1RA1LD_0RF0RG_1LC1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1RA_1LA1RD_0LF0LG_1RC1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_15 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LE_1RF1RC_0LC1LE_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RE_1LF1LC_0RC1RE_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_16 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LE_0LC1LD_1RF1RD_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1LD1RE_0RC1RD_1LF1LD_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_17 : ~halts (TM_from_str "1RB0LD_0LB1LC_0RA1LE_1LA1RF_1RD0LF_1RB0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1RC_0LA1RE_1RA1LF_1LD0RF_1LB0LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5248_18 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RF_0RD1LE_1RF1LA_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RD_1RA1LF_0LD1RE_1LF1RA_---1LG_0LB1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_19 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD---_0LE0RD_1LA0RF_0LB1RA_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD---_0RE0LD_1RA0LF_0RB1LA_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_20 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LA0RD_---1RE_1LF1RF_1RB0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_0RA0LD_---1LE_1RF1LF_1LB0RG_1RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_21 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD0RD_0RE1LA_1LB1RF_1RG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD0LD_0LE1RA_1RB1LF_1LG1LE_---1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5248_22 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1RD_0RE1LA_1LB1RF_0RG1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD1LD_0LE1RA_1RB1LF_0LG1LE_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5248_23 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1RC_1LF0RE_1RD1RC_0LA0LG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA1LC_1RF0LE_1LD1LC_0RA0RG_1LC0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5248_24 : ~halts (TM_from_str "1RB0LD_1RC0LG_0RD1LD_1RE0LF_1LA1LF_0LB0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_0LD1RD_1LE0RF_1RA1RF_0RB0LF_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
