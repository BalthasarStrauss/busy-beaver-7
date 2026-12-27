(* CTL7D_3771.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3771) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_00 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0LB_1LB0RE_0LC1RF_0RG1RD_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1LD0RB_1RB0LE_0RC1LF_0LG1LD_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_01 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RF_1LE0LF_0LF0LE_0RA0LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0LD0LF_1RE0RF_0RF0RE_0LA0RG_0RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3771_02 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0LE_0LC1RE_0RF1LF_0RG0LB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD0RE_0RC1LE_0LF1RF_0LG0RB_1LA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_03 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1RG_1LE0LC_0LF0LE_1RF1LD_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1LD1LG_1RE0RC_0RF0RE_1LF1RD_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_04 : ~halts (TM_from_str "1RB---_1RC1RD_0LD0LG_1RA0RE_1LC1RF_1RE0LC_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0RD0RG_1LA0LE_1RC1LF_1LE0RC_1RC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_05 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LG_0LF0LE_0LC0LB_1RE0RE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RG_0RF0RE_0RC0RB_1LE0LE_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_06 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RF_1LF1LE_0RG0LD_1RC0RB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LF_1RF1RE_0LG0RD_1LC0LB_1LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_07 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RD_1RB0LE_1LF0RE_1LG0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD1LD_1LB0RE_1RF0LE_1RG0LA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3771_08 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LB1LA_1LE1RG_1RF1RC_1RA0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_1RB1RA_1RE1LG_1LF1LC_1LA0LB_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_09 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LD1LC_1LA0LB_1RD1RF_0RG0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1RD1RC_1RA0RB_1LD1LF_0LG0LE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_10 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1LD_0RB0RF_1RD0RC_1RG0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LE_1RA1RD_0LB0LF_1LD0LC_1LG0RC_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_11 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RF_1LE0LE_0LA0LD_0RC1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LF_1RE0RE_0RA0RD_0LC1LG_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_12 : ~halts (TM_from_str "1RB0LA_0RC0LF_1RD0RG_1LE0RA_0RA1LF_0LD1LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RF_1LD0LG_1RE0LA_0LA1RF_0RD1RF_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_13 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD0LE_0LE---_1RA1LF_0LB0LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LB_1RD0RE_0RE---_1LA1RF_0RB0RG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_14 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD0RA_1LB0LD_1LF1LG_0LA1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_1RD0LA_1RB0RD_1RF1RG_0RA1RC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD1RE_1LB---_1LF0RC_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD1LE_1RB---_1RF0LC_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_16 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RG_1LD1LA_0LC0LF_---0LD_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LG_1RD1RA_0RC0RF_---0RD_0LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_17 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LD1LB_1LE1RF_1LA0RG_---1RG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RD1RB_1RE1LF_1RA0LG_---1LG_1LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3771_18 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE0LD_0LC1LE_1RA0LC_1RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE0RD_0RC1RE_1LA0RC_1LG---_0LB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_19 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LD1LC_0RE0LA_1RG1RB_0RD1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RD1RC_0LE0RA_1LG1LB_0LD1LF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_20 : ~halts (TM_from_str "1RB0LA_1LC1RC_1RF1RD_---0RE_0RF1RA_1LG1RF_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LC_1LF1LD_---0LE_0LF1LA_1RG1LF_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_21 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RA0LD_0LE1RF_0LF0RG_1LA1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LA0RD_0RE1LF_0RF0LG_1RA1RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_22 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3771_23 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0LE_1RE1LF_1RF0RG_1LA1LG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0RE_1LE1RF_1LF0LG_1RA1RG_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3771_24 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RF_1LE1RG_0LF0LE_1RC1LG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LF_1RE1LG_0RF0RE_1LC1RG_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
