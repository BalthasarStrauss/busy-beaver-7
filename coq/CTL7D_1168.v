(* CTL7D_1168.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1168) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_00 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LD_1LC1LE_1LF0RC_---0RG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RD_1RC1RE_1RF0LC_---0LG_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_01 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LG_1LE1RB_1RF0LE_1LA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0RG_1RE1LB_1LF0RE_1RA1LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_02 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD1LA_1LC1RE_0LF0RD_---0LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1LD1RA_1RC1LE_0RF0LD_---0RG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_03 : ~halts (TM_from_str "1RB1LD_0LB1LC_1RA1LC_0LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1RC_1LA1RC_0RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_04 : ~halts (TM_from_str "1RB1LD_0LC0LA_1LD1LC_1RE1LB_0LD1RF_1RG1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RA_1RD1RC_1LE1RB_0RD1LF_1LG1LE_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_05 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0LE0RB_1LB0RE_0RD1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1RD_0RE0LB_1RB0LE_0LD1RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1168_06 : ~halts (TM_from_str "1RB1LD_0LC1RA_1LA1LC_0LG0LE_---0RF_1RF0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LA_1RA1RC_0RG0RE_---0LF_1LF0LA_1RC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_07 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RF0RD_1LA0LF_0RC1RG_1LA1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LF0LD_1RA0RF_0LC1LG_1RA1RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_08 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1LE0LA_1RA0LD_0RG0RE_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LF_1RE0RA_1LA0RD_0LG0LE_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_09 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RD_1RE1LA_---0RF_1RB1RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LD_1LE1RA_---0LF_1LB1LG_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_10 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD0RA_0RE0RF_1LF0LB_1LB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RG_1LD0LA_0LE0LF_1RF0RB_1RB0RE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_11 : ~halts (TM_from_str "1RB1LD_0RC0RA_0RD---_0LE0RE_1RF0LF_1RG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LA_0LD---_0RE0LE_1LF0RF_1LG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_12 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0LG_1RA0LE_1RF0LC_0RD---_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD0RG_1LA0RE_1LF0RC_0LD---_1RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_13 : ~halts (TM_from_str "1RB1LD_0RC0RE_1RD1LE_0LA1LF_1RB0LG_1LA1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1LD1RE_0RA1RF_1LB0RG_1RA1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_14 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD0RD_0LE0LF_1LA0LE_1RB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD0LD_0RE0RF_1RA0RE_1LB1LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1168_15 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD0RF_1LA0LA_0RG1LA_0LC0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD0LF_1RA0RA_0LG1RA_0RC0LD_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_16 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RC_1LA0LA_1RA0RF_1LA1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LC_1RA0RA_1LA0LF_1RA1LG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1168_17 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RG_1RE0LA_---0RF_1LF1RA_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD1LG_1LE0RA_---0LF_1RF1LA_1RB0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_18 : ~halts (TM_from_str "1RB1LD_1LC---_1RE0RD_1LC0LE_0RF1LG_1LD1RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1LE0LD_1RC0RE_0LF1RG_1RD1LF_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_19 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RD0LB_1RE0RC_1LF0RC_---0LG_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LD0RB_1LE0LC_1RF0LC_---0RG_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1168_20 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RA_0LF0RB_1RC1LG_1RG---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LA_0RF0LB_1LC1RG_1LG---_1LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_21 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LC1LD_1RE0LA_---0RF_1RA0LC_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0RC1RD_1LE0RA_---0LF_1LA0RC_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1168_22 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RE0LD_0LC1LE_1LA0RF_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LE0RD_0RC1RE_1RA0LF_1LG1RF_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1168_23 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RG0LD_0RE1LG_1RF0LA_---1RC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LG0RD_0LE1RG_1LF0RA_---1LC_1RA0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1168_24 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RD0LB_0RF1RE_0RA1RG_---1RA_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1LD0RB_0LF1LE_0LA1LG_---1LA_0LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
