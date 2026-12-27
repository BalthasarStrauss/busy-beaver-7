(* CTL7D_4469.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4469) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_00 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RG_1LD0LE_1LF0LA_1RF1LE_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD1LG_1RD0RE_1RF0RA_1LF1RE_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_01 : ~halts (TM_from_str "1RB---_1LC0LG_1LA1LD_1LE1RF_0RD0LF_0RB0RF_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RA1RD_1RE1LF_0LD0RF_0LB0LF_1RG1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_02 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LD_1LE0RB_1RE0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0RD_1RE0LB_1LE0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_03 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0LF_1RE0RA_1LC1RG_0LC1LB_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0RF_1LE0LA_1RC1LG_0RC1RB_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_04 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LE_0LE0RB_0LE1LF_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RE_0RE0LB_0RE1RF_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_05 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LE_0LE0RB_0LF1LG_0LA1LF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RE_0RE0LB_0RF1RG_0RA1RF_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_06 : ~halts (TM_from_str "1RB0LA_1LC0LC_1LG0LD_1RE---_0RE0RF_1LC1LA_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_1RG0RD_1LE---_0LE0LF_1RC1RA_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_07 : ~halts (TM_from_str "1RB0LA_1LC0LE_---1LD_0RB---_1RF1LA_0RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---1RD_0LB---_1LF1RA_0LF1LG_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_08 : ~halts (TM_from_str "1RB0LA_1LC0LF_0LA1RD_0RD1RE_1LF0RD_---0LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0RA1LD_0LD1LE_1RF0LD_---0RG_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_09 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RD0LD_1RE1LF_0RE0RB_1LA---_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LD0RD_1LE1RF_0LE0LB_1RA---_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_10 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA0RD_0LE1LD_1RF---_0RF0RB_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA0LD_0RE1RD_1LF---_0LF0LB_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4469_11 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LE_1LE0LD_0RE1LA_1RG---_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RE_1RE0RD_0LE1RA_1LG---_0RB1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4469_12 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LD_1RE1LG_1LB0RF_0RF0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RD_1LE1RG_1RB0LF_0LF0LD_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4469_13 : ~halts (TM_from_str "1RB0LB_1LA0RC_0RC0RD_1LE0LB_0LE1LF_1LG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0LC_0LC0LD_1RE0RB_0RE1RF_1RG0RF_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4469_14 : ~halts (TM_from_str "1RB0LB_1RC0LC_0LD1RA_1LA0LE_1RF1LD_1RG---_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_0RD1LA_1RA0RE_1LF1RD_1LG---_1LD0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_15 : ~halts (TM_from_str "1RB0LB_1RC0LE_0LD0RF_1RE1LD_1LA0LF_1RG1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_0RD0LF_1LE1RD_1RA0RF_1LG1LA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_16 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LC1LD_1LE0LD_0LF---_1LA0LF_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_0RC1RD_1RE0RD_0RF---_1RA0RF_0LG1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_17 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RG_1RE0LE_1RA1LA_0RD1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LG_1LE0RE_1LA1RA_0LD1LE_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_18 : ~halts (TM_from_str "1RB0LF_0LC0LE_1LC0LD_1LE1LF_1LF1LC_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RE_1RC0RD_1RE1RF_1RF1RC_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_19 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE1LD_0LE---_1LA0RB_0LF1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LE1RD_0RE---_1RA0LB_0RF1RG_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_20 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_---0LE_0LA1LE_1LG1LB_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LB_---0RE_0RA1RE_1RG1RB_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_21 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LA0LD_0LC1RE_0RE0RF_1RC---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_1RA0RD_0RC1LE_0LE0LF_1LC---_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_22 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_0LE0LD_1LF---_0RF0RA_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_0RE0RD_1RF---_0LF0LA_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_23 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RF_0LE1LC_1RA0LC_0RG---_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LF_0RE1RC_1LA0RC_0LG---_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4469_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_0RE1LF_0RB0LC_1LG0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_0LE1RF_0LB0RC_1RG0RF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
