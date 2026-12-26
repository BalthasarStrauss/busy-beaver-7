(* CTL7D_2037.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2037) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2037_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LC_1LA1RF_1LC---_1LG1RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RC_1RA1LF_1RC---_1RG1LD_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2037_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LC_1LA1RF_1LF---_1LG1RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RC_1RA1LF_1RF---_1RG1LD_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2037_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LC_1LA1RF_1RB---_1LG1RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RC_1RA1LF_1LB---_1RG1LD_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LC_1RD0LB_1LF1RA_0LA---_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RC_1LD0RB_1RF1LA_0RA---_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LC_1RD0LB_1LF1RA_0LA---_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RC_1LD0RB_1RF1LA_0RA---_0LE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD1LC_1RA0LD_1RF0LD_1RD1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD1RC_1LA0RD_1LF0RD_1LD1LD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LF0LD_1RA0LF_0RC1RD_1RD0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RF0RD_1LA0RF_0LC1LD_1LD0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_07 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA0LD_1LA0LG_1RF---_1LG1RC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0LA0RD_1RA0RG_1LF---_1RG1LC_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_08 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA1LD_0LC0LF_---1LF_1LB0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0LA1RD_0RC0RF_---1RF_1RB0RD_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RD0LC_0LE---_1LF1LA_1LA0LB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0LD0RC_0RE---_1RF1RA_1RA0RB_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2037_10 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RD0LC_1LB1RD_---1RF_1RG0RA_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0LD0RC_1RB1LD_---1LF_1LG0LA_1LC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RF0LD_1RA0LC_1RF1RD_0LE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0LF0RD_1LA0RC_1LF1LD_0RE0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA0LD_0LB1RG_0LD0RF_1RA---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RA0RD_0RB1LG_0RD0LF_1LA---_0LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA0LD_1LB1LD_1RA1RF_0RB1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RA0RD_1RB1RD_1LA1LF_0LB1LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA0LD_1LC1LA_1RF0RA_1LA0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RA0RD_1RC1RA_1LF0LA_1RA0LD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_15 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_1LE1RA_1RF1LA_---1RD_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_1RE1LA_1LF1RA_---1LD_1RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_16 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_1LE1RA_1RF1LA_---1RD_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_1RE1LA_1LF1RA_---1LD_1RG1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_17 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_1RC0LC_1RF0RA_1RC1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_1LC0RC_1LF0LA_1LC1RA_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_18 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LD_1RA0LC_0RF0LE_1RA1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RD_1LA0RC_0LF0RE_1LA1LE_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_19 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LD_1RA0LC_1RF0RF_0RD1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RD_1LA0RC_1LF0LF_0LD1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_20 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LD_1RE0LC_0RF0LC_1RA0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RD_1LE0RC_0LF0RC_1LA0LD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_21 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1LC_1LE0LB_1RF0LD_1LC0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1RC_1RE0RB_1LF0RD_1RC0LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_22 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1LC_1LE0LF_1RF0LD_1LC0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1RC_1RE0RF_1LF0RD_1RC0LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_23 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LE0LD_0LB1LD_0LF1RF_0RA0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RE0RD_0RB1RD_0RF1LF_0LA0LD_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2037_24 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RA0LD_1RE1LD_0RC0LF_---0LA_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LA0RD_1LE1RD_0LC0RF_---0RA_1RF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
