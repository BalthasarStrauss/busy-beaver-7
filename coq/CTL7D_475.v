(* CTL7D_475.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 475) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_00 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LG_1LE---_0LA1RF_0LF1LC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD0RG_1RE---_0RA1LF_0RF1RC_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_01 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1LA_0LE---_1LF0LE_1LG0LF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD1RA_0RE---_1RF0RE_1RG0RF_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_02 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0LF_1RE1RB_1RF1LC_1LA0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD0RF_1LE1LB_1LF1RC_1RA0RD_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_03 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0LF_1RE1RB_1RF1LG_1LA0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD0RF_1LE1LB_1LF1RG_1RA0RD_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_04 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD0RE_0RE0LF_0LA1RC_1LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD0LE_0LE0RF_0RA1LC_1RG---_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_05 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD0RE_1LE---_1RF0LE_0LA0RB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD0LE_1RE---_1LF0RE_0RA0LB_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_06 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RA_1LE---_0LA0LF_1RF1RG_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD1LA_1RE---_0RA0RF_1LF1LG_0RB0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_07 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RC_0LE0RF_0RB0LF_1LE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD1LC_0RE0LF_0LB0RF_1RE0RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_08 : ~halts (TM_from_str "1RB0LG_0RC0RD_0RD0RF_1LE0LA_0LF1LC_0RD1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_0LD0LF_1RE0RA_0RF1RC_0LD1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_09 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0LF_1RE0RC_1LC1LB_1LC0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0RF_1LE0LC_1RC1RB_1RC0RC_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_10 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0LF_1RE0RC_1LE1LB_1LC0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0RF_1LE0LC_1RE1RB_1RC0RC_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_11 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0LG_1RE0RA_1RF0RG_1LC---_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0RG_1LE0LA_1LF0LG_1RC---_1RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_12 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1LC_1LD1RE_1RB0LF_1RE0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1RC_1RD1LE_1LB0RF_1LE0RE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_13 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1LC_1LE0LC_1RF---_0RA1LD_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1RC_1RE0RC_1LF---_0LA1RD_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_14 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LC0LD_1LA0LE_1RF0LD_0RF1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RC0RD_1RA0RE_1LF0RD_0LF1LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_15 : ~halts (TM_from_str "1RB0LG_0RC0RE_0LC1LD_1LA1RD_0RA1RF_1RA---_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0RC1RD_1RA1LD_0LA1LF_1LA---_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_16 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0LA_1LD1LA_1LF1LE_0RC1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0RA_1RD1RA_1RF1RE_0LC1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_17 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RF_1LE0LA_1LD1LC_0LB1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0LF_1RE0RA_1RD1RC_0RB1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_18 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LC1LD_1LA0RA_0RB1RF_---1RB_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RC1RD_1RA0LA_0LB1LF_---1LB_0RA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_19 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD0LA_0RB1LE_1RF1RG_0LD1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD0RA_0LB1RE_1LF1LG_0RD1RF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_475_20 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RC_1LE1LF_---0LF_1LB0RG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LC_1RE1RF_---0RF_1RB0LG_1RG1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_475_21 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RD_1LB0RG_0RA0LF_0LC---_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LD_1RB0LG_0LA0RF_0RC---_1RA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_22 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RD_1RE1LG_1RA1LF_---0LA_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LD_1LE1RG_1LA1RF_---0RA_0RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_23 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RF_1LE---_1RA0LE_0RA1LF_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LF_1RE---_1LA0RE_0LA1RF_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_475_24 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD0LB_1LE---_1LA1LE_1RA1LA_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0RD0RB_1RE---_1RA1RE_1LA1RA_0RD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
