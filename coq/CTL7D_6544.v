(* CTL7D_6544.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6544) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6544_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_1LE0RB_1LF0LA_1RA---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_1RE0LB_1RF0RA_1LA---_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_01 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD0RE_1LE0LF_0RA0LF_1RA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD0LE_1RE0RF_0LA0RF_1LA0RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_02 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0RA_1LE1RD_1LB0LE_1LA0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1LD0LA_1RE1LD_1RB0RE_1RA0LE_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_03 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RA1LD_1LE0RB_1RA0LF_1RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_1LA1RD_1RE0LB_1LA0RF_1LA1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6544_04 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LD1RF_---1LE_1LG0LA_0RE0RF_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1RD1LF_---1RE_1RG0RA_0LE0LF_1LD1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD0LG_0RB1RE_0RF0LA_1LC0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RD0RG_0LB1LE_0LF0RA_1RC0LG_1RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6544_06 : ~halts (TM_from_str "1RB1LC_0RC1LB_1LD0LE_1LA---_1RF1LA_0RG0RB_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RB_1RD0RE_1RA---_1LF1RA_0LG0LB_0LA1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_07 : ~halts (TM_from_str "1RB1LC_0RC1LD_1RD0LA_1LB0RE_1RG0LF_0LC---_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RD_1LD0RA_1RB0LE_1LG0RF_0RC---_0LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_08 : ~halts (TM_from_str "1RB1LC_1LC0LC_0LD1LB_0LE1LB_1RF---_0RF0RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_0RD1RB_0RE1RB_1LF---_0LF0LG_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6544_09 : ~halts (TM_from_str "1RB1LC_1RC1RD_0LA1LA_0LF1RE_1LA0RD_1RG---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_0RA1RA_0RF1LE_1RA0LD_1LG---_0LG0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_10 : ~halts (TM_from_str "1RB1LC_1RC1RD_1RD0RE_0LA0RB_---1RF_1LG0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1LD0LE_0RA0LB_---1LF_1RG0RG_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_11 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD0RG_1LE0LD_0RF1RB_1LF1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RD0LG_1RE0RD_0LF1LB_1RF1LE_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RF_1LE1LA_1RC0LD_1RG0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LF_1RE1RA_1LC0RD_1LG0RB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_13 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0LG_1RG1LE_0LC1RF_0RA0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0RG_1LG1RE_0RC1LF_0LA0RA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_14 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LC1RB_0RF0LA_1LB0LE_1LE0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RC1LB_0LF0RA_1RB0RE_1RE0LG_1RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_15 : ~halts (TM_from_str "1RB1LE_1RC1LA_0RD1RA_0LE1RB_0LF0RC_---1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_0LD1LA_0RE1LB_0RF0LC_---1RG_0RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_16 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---1RG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---1LG_0RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_17 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LF0RD_1LE---_0RB1RG_0LA0LD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_1RF0LD_1RE---_0LB1LG_0RA0RD_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_18 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RD_1RE0LA_1RA0LA_0LA1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD0LD_1LE0RA_1LA0RA_0RA1RA_---0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_19 : ~halts (TM_from_str "1RB1LF_1LB1RC_0RB1RD_0RE0LA_1LF0RG_1LC0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_0LB1LD_0LE0RA_1RF0LG_1RC0RF_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_20 : ~halts (TM_from_str "1RB1LF_1LC1RB_0RE0RD_1LA1RC_1RF1RG_0LA1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0LE0LD_1RA1LC_1LF1LG_0RA1RF_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_21 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RG_1LA0LD_1RA0RA_1LE0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0LG_1RA0RD_1LA0LA_1RE0LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_22 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LE0RD_1LB0RF_1RD0LE_1LE0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1RE0LD_1RB0LF_1LD0RE_1RE0LD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_23 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RE1LA_1RE---_1RF0LC_1LC0RF_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_1LE1RA_1LE---_1LF0RC_1RC0LF_0RC0RF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6544_24 : ~halts (TM_from_str "1RB1LG_0LC1RB_1LE0RD_1LB0RC_1RD0LF_1LA0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LB_1RE0LD_1RB0LC_1LD0RF_1RA0RF_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
