(* CTL7D_5526.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5526) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_00 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LC0LD_0RA1LE_1LD0LF_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RC0RD_0LA1RE_1RD0RF_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_01 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LF0LD_0RE1LB_1RC1LA_0RA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_1RF0RD_0LE1RB_1LC1RA_0LA0RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_02 : ~halts (TM_from_str "1RB0RD_0RC0RF_0RD0LD_1LE---_0LE1RA_1LG0RB_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_0LD0RD_1RE---_0RE1LA_1RG0LB_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_03 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD0LB_1RE1RC_1RF0LE_0RG---_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RG_1LD0RB_1LE1LC_1LF0RE_0LG---_1RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_04 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0LC_1LE0RB_1LF1LC_0RA1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD0RC_1RE0LB_1RF1RC_0LA1RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_05 : ~halts (TM_from_str "1RB0RD_1LC---_1RD0LB_1RG0LE_1LF1LE_0RA1LC_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LD0RB_1LG0RE_1RF1RE_0LA1RC_0LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_06 : ~halts (TM_from_str "1RB0RD_1LC0LE_0RA0LB_1LB1RA_0LF1LG_1RC1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_0LA0RB_1RB1LA_0RF1RG_1LC1RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_07 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG1RA_0RE1LA_1LF0RB_0LB---_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG1LA_0LE1RA_1RF0LB_0RB---_0RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_08 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LE0RA_1RC0LB_1LD1LF_1LG---_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_1RE0LA_1LC0RB_1RD1RF_1RG---_0RC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_09 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LC1RA_1LA0RG_1LF---_1LF0RA_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RC1LA_1RA0LG_1RF---_1RF0LA_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_10 : ~halts (TM_from_str "1RB0RD_1LC1LB_1LG1RA_0RE0RG_1LF---_0LF1RA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1RG1LA_0LE0LG_1RF---_0RF1LA_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5526_11 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LE1RA_1LC1RC_0RD0LF_0RB0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RE1LA_1RC1LC_0LD0RF_0LB0RA_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_12 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RA_0LA0LE_0RE1LB_1RC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LA_0RA0RE_0LE1RB_1LC1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_13 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA---_1LE0LA_0LF0LD_0LE1RA_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_0RA---_1RE0RA_0RF0RD_0RE1LA_0LB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_14 : ~halts (TM_from_str "1RB0RE_0LC1LG_---1LD_1RA0LC_0RF1RE_1LA1LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RG_---1RD_1LA0RC_0LF1LE_1RA1RG_1LD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_15 : ~halts (TM_from_str "1RB0RE_0RC0LF_0RD0RB_1LD1LE_1RC---_1LF0LG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_0LD0LB_1RD1RE_1LC---_1RF0RG_0RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_16 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_1LA1RA_0LE0LF_1LG---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_1RA1LA_0RE0RF_1RG---_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_17 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_0RA1LG_1LB1RE_1RA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RB_0LA1RG_1RB1LE_1LA0RD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_0RE1LF_1LA0RA_1RG0LC_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---0RD_0LE1RF_1RA0LA_1LG0RC_1RE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_19 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RE0LD_0RA1LF_1RA0LG_---0LE_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1LE0RD_0LA1RF_1LA0RG_---0RE_1LD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_20 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RB0LC_1RA1RB_1LE0LF_---1LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0LB0RC_1LA1LB_1RE0RF_---1RG_1LC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_21 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LA_1LC1LE_1RG0LF_0LB1LB_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RA_1RC1RE_1LG0RF_0RB1RB_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5526_22 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_0LD1RA_1LE0RB_0LB0RG_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD---_0RD1LA_1RE0LB_0RB0LG_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5526_23 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LC_1RA0LC_1RF---_1RC0LG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0RC_1LA0RC_1LF---_1LC0RG_0LD0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5526_24 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LC_1RA0LC_0RF---_0LA0RD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0RC_1LA0RC_0LF---_0RA0LD_0LC0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
