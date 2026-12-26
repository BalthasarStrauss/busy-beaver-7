(* CTL7D_2142.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2142) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_00 : ~halts (TM_from_str "1RB1RG_1LC0LF_0LD0RD_1LG0LE_0RF---_1RD0RD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0RD0LD_1RG0RE_0LF---_1LD0LD_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_1LD1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_1RD1LF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LG1LA_0RB1LE_1RF0LE_0RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RG1RA_0LB1RE_1LF0RE_0LA0RD_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LD_1RA0LC_0RF1RD_0LC0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RD_1LA0RC_0LF1LD_0RC0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0RB0LC_1RA1RB_1RE1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0LB0RC_1LA1LB_1LE1LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2142_05 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LD1LC_0LE0LE_1RF0LE_1RA---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1RD1RC_0RE0RE_1LF0RE_1LA---_0LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_06 : ~halts (TM_from_str "1RB1RG_1LC1LA_---1LD_1LE1RA_1LF1LA_1RD0LE_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_---1RD_1RE1LA_1RF1RA_1LD0RE_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2142_07 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1LA_1RA0RE_0LA0LF_1RF0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD1RA_1LA0LE_0RA0RF_1LF0LD_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_08 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_0LE1LF_1LA1LE_---0LC_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_0RE1RF_1RA1RE_---0RC_0LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_09 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LA1LD_1LC0LD_1RD1RF_0RA1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RA1RD_1RC0RD_1LD1LF_0LA1RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_10 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_1LE0LB_0RB1RF_0RD0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RC_1RE0RB_0LB1LF_0LD0LA_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_11 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_1LE0LB_0RB1RF_0RD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RC_1RE0RB_0LB1LF_0LD0LA_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_12 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LD_1RE0LC_1RF0RD_1RA0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RD_1LE0RC_1LF0LD_1LA0LF_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_13 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1LB_0LE0LC_1RF1RC_0RA---_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1RB_0RE0RC_1LF1LC_0LA---_0RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_14 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1LB_0RB0LC_1RF0RB_0RD1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1RB_0LB0RC_1LF0LB_0LD1LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_15 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1LB_0RB0LC_1RF0RB_1LD1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1RB_0LB0RC_1LF0LB_1RD1LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_16 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1LC_1LA0RG_---0RF_0RC1RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1RC_1RA0LG_---0LF_0LC1LA_1LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_17 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LE0LD_0LC0RA_1RF0RC_0RA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RE0RD_0RC0LA_1LF0LC_0LA1LB_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_18 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LE0LD_0LC0RA_1RF0RC_0RA1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RE0RD_0RC0LA_1LF0LC_0LA1LB_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_19 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LE0LD_0RC0LC_1RF0LC_1RA0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RE0RD_0LC0RC_1LF0RC_1LA0LF_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2142_20 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LG0LD_0LE---_1LF0LF_1LB0RA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RG0RD_0RE---_1RF0RF_1RB0LA_1RA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2142_21 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LG0LD_0LE---_1LF0LF_1LB0RA_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RG0RD_0RE---_1RF0RF_1RB0LA_1RA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_22 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RA0LD_1LA1RF_1LE0RD_0RC1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LA0RD_1RA1LF_1RE0LD_0LC1RB_---1RF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_23 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RA0LD_1LA1RF_1LF0RD_0RC1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LA0RD_1RA1LF_1RF0LD_0LC1RB_---1RF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2142_24 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RB0LD_1RA0LC_0RF0LB_1RA1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LB0RD_1LA0RC_0LF0RB_1LA1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
