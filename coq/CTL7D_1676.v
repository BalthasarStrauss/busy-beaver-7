(* CTL7D_1676.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1676) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1676_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_0RA0LF_0RA1RG_0LE0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_0LA0RF_0LA1LG_0RE0RA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0LD_0LF0RE_1RF0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0RD_0RF0LE_1LF0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_02 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0LD_0LF0RG_1RF0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0RD_0RF0LG_1LF0LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_03 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0LD_0LF1RF_1LA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0RD_0RF1LF_1RA0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_04 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0LD_0LF1RF_1RF0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0RD_0RF1LF_1LF0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_05 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0LD_0LF1RF_1RG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0RD_0RF1LF_1LG0LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_06 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0LD_0LF1RG_0LE0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0RD_0RF1LG_0RE0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0LD_0LF1RG_1RF0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0RD_0RF1LG_1LF0LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_08 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0LF_1LD0RG_0LB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0RF_1RD0LG_0RB0RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_09 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA1RE_1LF0RG_0LB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA1LE_1RF0LG_0RB0RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1676_10 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LD_1LE1LC_0RE1RF_0RG1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RD_1RE1RC_0LE1LF_0LG1LA_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_11 : ~halts (TM_from_str "1RB1RE_1LC1RE_---0LD_0LE1LB_1LF0LG_1RA1LE_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_---0RD_0RE1RB_1RF0RG_1LA1RE_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_12 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LD0LB_0RA0LC_0RF---_1RG0RF_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_0RD0RB_0LA0RC_0LF---_1LG0LF_0LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1676_13 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LD1LC_1RA0RB_0RD0LF_---1LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_0RD1RC_1LA0LB_0LD0RF_---1RG_0RE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1676_14 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RA0LD_1RE1LF_1RB1RG_0LE0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_0LA0RD_1LE1RF_1LB1LG_0RE0RC_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_15 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LD0LB_0RB0LF_0RF0RC_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RD0RB_0LB0RF_0LF0LC_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_16 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LD0LC_1LA1LF_1RA1RF_1LG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RD0RC_1RA1RF_1LA1LF_1RG0RD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_17 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LD0LC_1LA1LF_1RA1RF_1LG0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RD0RC_1RA1RF_1LA1LF_1RG0RD_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_18 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LD0LC_1LE1LF_1RA0RB_1LG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RD0RC_1RE1RF_1LA0LB_1RG0RD_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1676_19 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LD0LD_1LA0LC_0LF0LE_1RF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RD0RD_1RA0RC_0RF0RE_1LF0LG_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_20 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RB1LD_1LC0LC_0RA0RF_0RG0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1LB1RD_1RC0RC_0LA0LF_0LG0RE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_21 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RB1LD_1LC0LC_0RA0RF_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1LB1RD_1RC0RC_0LA0LF_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_22 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RB1LD_1LC0LC_0RA0RF_0RG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1LB1RD_1RC0RC_0LA0LF_0LG1LB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1676_23 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RD0LB_---1RA_1LF0RG_0RC1LE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1LD0RB_---1LA_1RF0LG_0LC1RE_1RC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1676_24 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RD0LB_0RA1RD_1LF1LG_---1LE_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1LD0RB_0LA1LD_1RF1RG_---1RE_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
