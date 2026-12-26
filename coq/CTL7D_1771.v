(* CTL7D_1771.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1771) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1771_00 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD1RA_1RE---_1LA1LG_1LG0LA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD1LA_1LE---_1RA1RG_1RG0RA_0RA1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_01 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RA_1RE---_1LG1LC_0LE1LA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LA_1LE---_1RG1RC_0RE1RA_0RA1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_02 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1LD_1LC0RE_1LG0RA_0RF0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1RD_1RC0LE_1RG0LA_0LF0RE_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1771_03 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RD_1RC1LA_1RB1RC_0LB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LD_1LC1RA_1LB1LC_0RB1RG_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_04 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RD1LC_1LE0RC_1LF1LE_1LG0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LD1RC_1RE0LC_1RF1RE_1RG0RB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1771_05 : ~halts (TM_from_str "1RB1LF_1LC0LB_0LG0RD_0RC1RE_1LA---_0LC1LB_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_0RG0LD_0LC1LE_1RA---_0RC1RB_1LD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_06 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1LG1LB_0RD1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1RG1RB_0LD1RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1771_07 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RE0RD_1RB0LF_0LA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LE0LD_1LB0RF_0RA0LG_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_1RB0RE_1LF0LC_0RE0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_1LB0LE_1RF0RC_0LE0RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LD_1LA1RE_0LF1LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA0RD_1RA1LE_0RF1RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LC0LA_1RB0RD_1LG1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_0RC0RA_1LB0LD_1RG1RE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LB_1LA0LC_1LC1RA_1LG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1RB_1RA0RC_1RC1LA_1RG1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RD0LC_0RE---_1LA1RE_0LA1LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LD0RC_0LE---_1RA1LE_0RA1RG_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_13 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RA1LD_0RE0LC_---0LC_1RG0LF_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LA1RD_0LE0RC_---0RC_1LG0RF_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_14 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RD1RC_1LD1RE_1RG0RA_0LA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0LD1LC_1RD1LE_1LG0LA_0RA1RA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_15 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD1RG_0RA0LE_---1LC_0LD1LA_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD1LG_0LA0RE_---1RC_0RD1RA_0LD0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_16 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1RF1LC_1RA0LF_---1LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LB_1LF1RC_1LA0RF_---1RG_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_17 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LA1LB_0RF1RE_1LC0RD_1RE1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1RA1RB_0LF1LE_1RC0LD_1LE1RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_18 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RA0LD_1LB0RE_---1RF_0RA0LG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1LA0RD_1RB0LE_---1LF_0LA0RG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_19 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RE1LA_1LC0LD_---0RF_1LC1RF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1LE1RA_1RC0RD_---0LF_1RC1LF_0RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_20 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LD0LB_1LA0RF_1LF0RB_1RD0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_1RD0RB_1RA0LF_1RF0LB_1LD0RE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_21 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LA_1LE0RF_1LB0LD_1LD0RG_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RA_1RE0LF_1RB0RD_1RD0LG_0LC1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_22 : ~halts (TM_from_str "1RB1LG_0RC0LA_0RD1RA_1LD1RE_0LB1RF_---1RA_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0LD1LA_1RD1LE_0RB1LF_---1LA_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1771_23 : ~halts (TM_from_str "1RB1LG_0RC0LA_1LD0LA_1RE0LD_1RE0RF_1LA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1RD0RA_1LE0RD_1LE0LF_1RA1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1771_24 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD1RF_0RE0LC_0RF---_1LG1RB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1LD1LF_0LE0RC_0LF---_1RG1LB_0RA1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
