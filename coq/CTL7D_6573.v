(* CTL7D_6573.v — 22 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6573) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_00 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RA_0LE1LF_1RB1LE_1RG1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LA_0RE1RF_1LB1RE_1LG1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1LE1LB_0LB---_0LG0RG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1RE1RB_0RB---_0RG0LG_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_02 : ~halts (TM_from_str "1RB1RB_1RC---_0RD0RF_1LE0LD_0RF0RA_1RG0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_0LD0LF_1RE0RD_0LF0LA_1LG0RG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_03 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD0LF_0RA1RE_1LA1LF_0LG1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD0RF_0LA1LE_1RA1RF_0RG1RE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_04 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LD_0LE1RG_0RF1LE_0RA1LD_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RD_0RE1LG_0LF1RE_0LA1RD_0RG1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_05 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD1RF_0RE1RA_1LF---_0LG0RE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_0RD1LF_0LE1LA_1RF---_0RG0LE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_06 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_0LD1LE_1LA0LE_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_0RD1RE_1RA0RE_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_07 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF0LD_0LE1LG_1RC1LE_1RB---_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LF0RD_0RE1RG_1LC1RE_1LB---_0LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_08 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD1RD_0LE0RC_1RF0LD_0LF1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD1LD_0RE0LC_1LF0RD_0RF1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6573_09 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RD1LB_1RB0LE_1RF0RC_1LG1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LD1RB_1LB0RE_1LF0LC_1RG1RB_---1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6573_10 : ~halts (TM_from_str "1RB1RD_1LC1RF_---0RA_1RE0LE_1LA1LE_1RG0LC_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_---0LA_1LE0RE_1RA1RE_1LG0RC_0RD0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6573_11 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RD0LD_1LC1LE_1RA0RC_1LD0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_0LD0RD_1RC1RE_1LA0LC_1RD0LG_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_12 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0LC_1LE0RG_0RF1RC_---1RD_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD0RC_1RE0LG_0LF1LC_---1LD_1LA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_13 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD1LF_1RA1LE_1RF0LB_---0RD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_1RD1RF_1LA1RE_1LF0RB_---0LD_1RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_14 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LE0RD_1LB0RC_1RD1LA_1RC0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_1RE0LD_1RB0LC_1LD1RA_1LC0RE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_15 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0LE_1RC0RG_1LG1LB_1RD---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0RE_1LC0LG_1RG1RB_1LD---_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_16 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD0LB_1LC0RE_0RF---_1RG0RG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD0RB_1RC0LE_0LF---_1LG0LG_1RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6573_17 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1LC_---0LE_0RF1LE_1RA0LB_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1RC_---0RE_0LF1RE_1LA0RB_1LB0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_18 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0RA_1LE1RE_0LA0RD_0LG---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_0LD0LA_1RE1LE_0RA0LD_0RG---_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_19 : ~halts (TM_from_str "1RB1RG_0LC0LD_0LD0RC_1LE0RF_1LA0LE_1RA---_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_0RD0LC_1RE0LF_1RA0RE_1LA---_0LD0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_20 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RD_0LE0RC_1RF0LD_1RB1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LD_0RE0LC_1LF0RD_1LB1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6573_21 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD1RB_1LE1RG_---1LF_1LA0LD_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1LD1LB_1RE1LG_---1RF_1RA0RD_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
