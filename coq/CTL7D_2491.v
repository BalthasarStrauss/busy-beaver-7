(* CTL7D_2491.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2491) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_00 : ~halts (TM_from_str "1RB0LC_0LC1LB_1RD0LD_0RE0LF_1LA1RD_1LG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RB_1LD0RD_0LE0RF_1RA1LD_1RG1LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_01 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LF_1LE1LE_1RA0LD_0RG1RE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD1RF_1RE1RE_1LA0RD_0LG1LE_1LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_02 : ~halts (TM_from_str "1RB0LC_0RC0LD_1RD1RE_1LB0LF_0RA0RG_1RE1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RD_1LD1LE_1RB0RF_0LA0LG_1LE1RD_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_03 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LC1LD_0RE1RF_0RG0LF_1RA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RC1RD_0LE1LF_0LG0RF_1LA0RE_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2491_04 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RE_0LA0LC_1RF---_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LE_0RA0RC_1LF---_1LB0RG_1RF1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_05 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD0LD_1RE1LA_1LF1LB_0LC1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1LD0RD_1LE1RA_1RF1RB_0RC1RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_06 : ~halts (TM_from_str "1RB0LC_0RC1LG_1RD1LC_0RE0LF_1LF0LB_1LB0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RG_1LD1RC_0LE0RF_1RF0RB_1RB0RA_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_07 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD0LE_1LC1RA_1LC0LC_0RG---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1LD0RE_1RC1LA_1RC0RC_0LG---_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_08 : ~halts (TM_from_str "1RB0LC_1LA0LC_1RD0LA_0RE0RG_1RF1RD_1LC---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RC_1LD0RA_0LE0LG_1LF1LD_1RC---_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_09 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD0RD_1RE0LF_0RF0RC_1LC1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1RD0LD_1LE0RF_0LF0LC_1RC1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_10 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LA_1RE0RF_1RA0LB_1RG---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD0RA_1LE0LF_1LA0RB_1LG---_0RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_11 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD1LF_0RE---_1RG1RA_0LA0LA_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD1RF_0LE---_1LG1LA_0RA0RA_1LA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LE_1RA---_1LF0LG_1RF0RE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RE_1LA---_1RF0RG_1LF0LE_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LA_1LA0LB_1RF0RD_1LC1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RA_1RA0RB_1LF0LD_1RC1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1RE_0RF1LE_1LC1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA1LE_0LF1RE_1RC1RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2491_15 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LA_0LE0LG_1LB0RF_1RB1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RA_0RE0RG_1RB0LF_1LB1LE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_16 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LD_1RE1LF_1LG1LB_---0RG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RD_1LE1RF_1RG1RB_---0LG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_17 : ~halts (TM_from_str "1RB0LC_1LA1LC_1RA0LD_0RE1LA_1RF0RG_1RA1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RC_1LA0RD_0LE1RA_1LF0LG_1LA1LD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_18 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LE_1RB0RG_1LC1LF_0RD0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD0RE_1LB0LG_1RC1RF_0LD0RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_19 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LA_0LE---_1RC0RF_1LB0RA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RA_0RE---_1LC0LF_1RB0LA_0LE0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_20 : ~halts (TM_from_str "1RB0LC_1LC---_1LD0LD_0RE0LG_1LB1RF_1RA0RD_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RD0RD_0LE0RG_1RB1LF_1LA0LD_1LD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_21 : ~halts (TM_from_str "1RB0LC_1LC0LA_1RD1LA_0RE---_1RF1LB_0RC0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RA_1LD1RA_0LE---_1LF1RB_0LC0LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_22 : ~halts (TM_from_str "1RB0LC_1LC0LB_0RE1LD_1RB1RA_1RF1RE_0RG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_0LE1RD_1LB1LA_1LF1LE_0LG---_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_23 : ~halts (TM_from_str "1RB0LC_1LC0LD_1LA0LB_0RB1RE_1RF---_0RA1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1RA0RB_0LB1LE_1LF---_0LA1LG_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2491_24 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LA0RD_0RB1RE_1LF1RG_0LB0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_1RA0LD_0LB1LE_1RF1LG_0RB0LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
