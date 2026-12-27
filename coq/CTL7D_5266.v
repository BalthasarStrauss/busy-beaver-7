(* CTL7D_5266.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5266) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_00 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LF0LD_0RA1LC_1RA---_0LG0LF_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_0RF0RD_0LA1RC_1LA---_0RG0RF_1LE0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_01 : ~halts (TM_from_str "1RB0RB_0LC0LB_0RD1LB_1LC1RE_1RA0RF_1RD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RB_0LD1RB_1RC1LE_1LA0LF_1LD0LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_02 : ~halts (TM_from_str "1RB0RB_0RC0RD_1LA0LF_1RE0RG_1LF0RC_0LC0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LD_1RA0RF_1LE0LG_1RF0LC_0RC0RE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_03 : ~halts (TM_from_str "1RB0RB_1LC0LC_1RD1LD_1RE1RF_---0RA_1LD1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RC_1LD1RD_1LE1LF_---0LA_1RD1RG_0RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5266_04 : ~halts (TM_from_str "1RB0RB_1LC0LE_1LE1RD_1RC0RC_0LA0LF_0LG0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_1RE1LD_1LC0LC_0RA0RF_0RG0RB_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_05 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LF1LD_0RE0LD_1LB0LB_1RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_0RF1RD_0LE0RD_1RB0RB_1LA0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_06 : ~halts (TM_from_str "1RB0RB_1LC0RF_---1RD_1LG0RE_1LA0LG_1RD0RA_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_---1LD_1RG0LE_1RA0RG_1LD0LA_0RE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_07 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LD1RA_0LE0LB_1RF0LF_0LC---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1RD1LA_0RE0RB_1LF0RF_0RC---_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5266_08 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1LE_0LE0LC_1RF0RD_0LB1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD1RE_0RE0RC_1LF0LD_0RB1LE_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_09 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RA0RD_1RE0LE_1LF1LE_0RG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_1LA0LD_1LE0RE_1RF1RE_0LG1RD_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_10 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD1RG_1LD1RE_1LF1LE_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD1LG_1RD1LE_1RF1RE_1RA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_11 : ~halts (TM_from_str "1RB0RC_1LA1RA_0RF0LD_1LE---_1LC0LE_1LG1LF_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LA_0LF0RD_1RE---_1RC0RE_1RG1RF_0LB1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5266_12 : ~halts (TM_from_str "1RB0RC_1LB0RA_1RD1RD_1LE1LB_0LF0LD_1LA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LA_1LD1LD_1RE1RB_0RF0RD_1RA0RG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_13 : ~halts (TM_from_str "1RB0RC_1LC---_1LE1RD_1RF0LE_0LA1LD_1RE1RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RE1LD_1LF0RE_0RA1RD_1LE1LG_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_14 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_0RA1LE_0LD0LD_1RG1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_0LA1RE_0RD0RD_1LG1RG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5266_15 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD1LB_0LF0RE_---0RA_0LA0LD_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD1RB_0RF0LE_---0LA_0RA0RD_0LA1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_16 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LF1LD_1LA0RA_---1RD_1LG0RC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RF1RD_1RA0LA_---1LD_1RG0LC_0RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_17 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1RF1RE_0RA0RF_0LC0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1LD0RB_1LF1LE_0LA0LF_0RC0RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_18 : ~halts (TM_from_str "1RB0RC_1LC1LE_1LA0LD_0LB0LF_1LG0RF_0RA1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1RA0RD_0RB0RF_1RG0LF_0LA1LF_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_19 : ~halts (TM_from_str "1RB0RC_1LC1RD_0RC1LD_0RE0LG_---1RF_1RA1RA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0LC1RD_0LE0RG_---1LF_1LA1LA_1RB1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5266_20 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1RG_1LF0LE_0LD1RA_1RC0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1RD1LG_1RF0RE_0RD1LA_1LC0RF_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_21 : ~halts (TM_from_str "1RB0RD_0LC0LG_1LD1LB_0LE0RF_1RC---_1RA1RF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RG_1RD1RB_0RE0LF_1LC---_1LA1LF_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_22 : ~halts (TM_from_str "1RB0RD_0RC0LC_0LD1RE_1LB0LF_0RA1RG_1LC0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RC_0RD1LE_1RB0RF_0LA1LG_1RC0RC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_23 : ~halts (TM_from_str "1RB0RD_1LC0LC_1LD1LB_1RE1LF_0RA1RA_0LG1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_1RD1RB_1LE1RF_0LA1LA_0RG1RC_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5266_24 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0RD_1RC0LE_1LB---_1LC1LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA0LD_1LC0RE_1RB---_1RC1RG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
