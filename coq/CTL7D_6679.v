(* CTL7D_6679.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6679) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_00 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RE1RD_0RF0LA_0LA1RC_1LB0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0LE1LD_0LF0RA_0RA1LC_1RB0LG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6679_01 : ~halts (TM_from_str "1RB1LB_1LC1RC_---0LD_1LE0RF_1RF0LE_1LG0RD_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_---0RD_1RE0LF_1LF0RE_1RG0LD_0RD0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC1RA_1RE0LE_1LF1LC_0LG---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC1LA_1LE0RE_1RF1RC_0RG---_1RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_03 : ~halts (TM_from_str "1RB1LE_0RC1LC_1RD0RD_1RE0LA_1LA1LF_0LG0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1LD0LD_1LE0RA_1RA1RF_0RG0LB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_04 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LC1RB_0RG0LE_---1LF_1LB0LF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RC1LB_0LG0RE_---1RF_1RB0RF_1LA0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_05 : ~halts (TM_from_str "1RB1LE_1LC---_0RF1RD_0RG0LA_1LC0LB_0LA1RC_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LF1LD_0LG0RA_1RC0RB_0RA1LC_1RB0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6679_06 : ~halts (TM_from_str "1RB1LE_1LC---_1LE1RD_1RA0RC_0LA1LF_1LG0RF_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RE1LD_1LA0LC_0RA1RF_1RG0LF_1RB1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_07 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RB1RD_0RF0LA_1LC0LE_1LE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_1LB1LD_0LF0RA_1RC0RE_1RE0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE1RD_0RG0LA_1LC0LB_1RC---_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LE1LD_0LG0RA_1RC0RB_1LC---_1RE0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_09 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD1RA_0LE1LD_0RB0LE_0RG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD1LA_0RE1RD_0LB0RE_0LG0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_10 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LD1RD_1RE1LF_0RC1LB_1LA0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_1RD1LD_1LE1RF_0LC1RB_1RA0RD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_11 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD0RC_1RE0LE_1LF---_1LF0LG_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_0LD0LC_1LE0RE_1RF---_1RF0RG_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_---1RD_1LG1LE_1LA1LE_0RD1RB_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---1LD_1RG1RE_1RA1RE_0LD1LB_0RE1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6679_13 : ~halts (TM_from_str "1RB1RA_0LC---_1RF0LD_1RA0LE_1RC1LE_0RG0RF_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC---_1LF0RD_1LA0RE_1LC1RE_0LG0LF_1RD1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6679_14 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD---_1LE1LD_0RA0LD_1RG0LE_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD---_1RE1RD_0LA0RD_1LG0RE_0RD1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6679_15 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD1RG_1LE1LD_0RA0LD_1RA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD1LG_1RE1RD_0LA0RD_1LA0RE_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_16 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1LC0LE_1LG1LB_0LB1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1RC0RE_1RG1RB_0RB1LC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_17 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_0LE1RG_0RF1LE_0RA1LD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_0RE1LG_0LF1RE_0LA1RD_1RA1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_18 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RG_0LF1LE_0RG1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LG_0RF1RE_0LG1RE_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_19 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RE1LD_---0RB_1LF0RG_1LA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LE1RD_---0LB_1RF0LG_1RA0RB_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_20 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG0LD_0LD1LB_1LA0RF_1RA---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LG0RD_0RD1RB_1RA0LF_1LA---_1RD0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_21 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_0RF1LE_0RC0LB_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_0LF1RE_0LC0RB_1RB0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6679_22 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LG0LD_1LE0RA_0RE1LF_0LB---_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RG0RD_1RE0LA_0LE1RF_0RB---_1LD1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_23 : ~halts (TM_from_str "1RB1RD_0LC---_0LG1LD_0RE0LC_1LC1RF_1RA0RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_0RG1RD_0LE0RC_1RC1LF_1LA0LG_1LE0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6679_24 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LE0LD_1LC0LC_1RF1RF_1LB---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RE0RD_1RC0RC_1LF1LF_1RB---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
