(* CTL7D_3296.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3296) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_00 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LB_0RB0RE_1RA1RF_1LG0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA0RB_0LB0LE_1LA1LF_1RG0RD_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1LA0LC_1RB1RF_0RB1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1RA0RC_1LB1LF_0LB1LG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_02 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LE1LD_1RE0LA_1LG0RF_1LA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RE1RD_1LE0RA_1RG0LF_1RA1LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3296_03 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RG0LD_1LE0LC_1RF0LA_0RA0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LG0RD_1RE0RC_1LF0RA_0LA0LF_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_04 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1RG1RE_0LA1LE_1RD0LA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LF_1LG1LE_0RA1RE_1LD0RA_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_05 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RA_---0LE_1LB1LF_0LE1LE_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD0LA_---0RE_1RB1RF_0RE1RE_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3296_06 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0RD_1LE1RB_0LF1LG_0LC1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0LD_1RE1LB_0RF1RG_0RC1RD_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_07 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0LE_1LA0LD_0LG1RF_0RA---_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0RE_1RA0RD_0RG1LF_0LA---_1RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3296_08 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RA_0LE0LC_1LA1RF_0LG1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LA_0RE0RC_1RA1LF_0RG1RF_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_09 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD1RF_0LB0LE_1LF0LD_1RA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD1LF_0RB0RE_1RF0RD_1LA1RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_10 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_1RF0RG_1RB0RF_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE---_1LF0LG_1LB0LF_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_11 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB1RE_0LA0LB_1RC0RF_0RG1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RB1LE_0RA0RB_1LC0LF_0LG1LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LE_1LA1LD_---0RF_0RG0RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RE_1RA1RD_---0LF_0LG0LD_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3296_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0RA_0RE---_1LF0RG_1LG0LG_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1LD0LA_0LE---_1RF0LG_1RG0RG_1LB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_14 : ~halts (TM_from_str "1RB0LD_0LC---_0LD1LC_0RE0LF_1LF1RF_1RG1LA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0RD1RC_0LE0RF_1RF1LF_1LG1RA_1RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_15 : ~halts (TM_from_str "1RB0LD_0LC0RE_---0RD_1LA0LF_0RF0LA_1LG1LA_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_---0LD_1RA0RF_0LF0RA_1RG1RA_1RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_16 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD1LB_1RA0RC_1LF0RA_---0LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1LD1RB_1LA0LC_1RF0LA_---0RG_0RA0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_17 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RE1LD_1LA0LA_1RG0RF_1LA---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1LE1RD_1RA0RA_1LG0LF_1RA---_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3296_18 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0RG_1LE1RF_1RA0LD_1LG0RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_0LD0LG_1RE1LF_1LA0RD_1RG0LA_0RA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3296_19 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0RG_1LE1RF_1RE0LD_1LG0RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_0LD0LG_1RE1LF_1LE0RD_1RG0LA_0RA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_20 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD0RF_0LE0LF_1RE1RC_1RG0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1RD0LF_0RE0RF_1LE1LC_1LG0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_21 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD1RF_1LD1LE_1LB1LE_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD1LF_1RD1RE_1RB1RE_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_22 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LD1RD_1RE1LG_1LF1RA_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_0RD1LD_1LE1RG_1RF1LA_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_23 : ~halts (TM_from_str "1RB0LD_0RC0LG_1RD0LB_1RE1LG_1LF1LB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1LD0RB_1LE1RG_1RF1RB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3296_24 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE1LF_0LA1LE_0LB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE1RF_0RA1RE_0RB0RG_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
