(* CTL7D_6275.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6275) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_0RG0LE_1LF1LA_0RE1LB_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_0LG0RE_1RF1RA_0LE1RB_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_01 : ~halts (TM_from_str "1RB---_0LC1RE_0RD1RC_1LA1RG_1LF0LF_0RC1LE_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LD1LC_1RA1LG_1RF0RF_0LC1RE_1LD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_02 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_1LE0LF_0LE1RB_1LA0RF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_1RE0RF_0RE1LB_1RA0LF_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_03 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_1LE0RF_0LE1RD_1LA0LE_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_1RE0LF_0RE1LD_1RA0RE_1RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_04 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LF_1LE1LB_0LE1RA_1LF1RD_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RF_1RE1RB_0RE1LA_1RF1LD_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_05 : ~halts (TM_from_str "1RB---_0RC1LE_1LD---_0LD1RA_0RF0RE_0RC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD---_0RD1LA_0LF0LE_0LC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_06 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0LF_0LD1RA_1LG1RC_1RE0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD0RF_0RD1LA_1RG1LC_1LE0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_07 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RB_0LE0LF_0RB1RF_0LB0RE_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LB_0RE0RF_0LB1LF_0RB0LE_0RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_08 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0RF_1LE0RF_1LC0LA_0RG1RB_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD0LF_1RE0LF_1RC0RA_0LG1LB_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_09 : ~halts (TM_from_str "1RB---_1LB1RC_0RD0RC_1LE1LD_1LF0RA_1LG0RC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LD0LC_1RE1RD_1RF0LA_1RG0LC_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_0LE1LA_1RF0LB_1RG1RB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_0RE1RA_1LF0RB_1LG1LB_1RG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_11 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RF_1RF0LE_0RE1LB_0RC1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LF_1LF0RE_0LE1RB_0LC1LG_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_12 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RC_1RE0LG_1LB1RA_0LF0LE_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LC_1LE0RG_1RB1LA_0RF0RE_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_13 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LB_0RE0RD_1RF0LF_1LF0LG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1RB_0LE0LD_1LF0RF_1RF0RG_1RA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6275_14 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RA_0RC1RE_1LF1RE_1LD0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0LA_0LC1LE_1RF1LE_1RD0RG_0LB0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_15 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LG0LD_1LA0RD_0RF---_0RB1LA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RG0RD_1RA0LD_0LF---_0LB1RA_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_16 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF1LD_1LA0LF_1RB0LD_0LB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0LF1RD_1RA0RF_1LB0RD_0RB1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_17 : ~halts (TM_from_str "1RB0LC_0LA1RF_0LD1LA_0LE1LD_0RF0RC_0RG---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LF_0RD1RA_0RE1RD_0LF0LC_0LG---_1LC1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_18 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0LE_1LE---_1LG0RF_1RA1LA_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD0RE_1RE---_1RG0LF_1LA1RA_1RF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_19 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LB1LD_1RE1LG_1LA0RF_1RE0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_1RB1RD_1LE1RG_1RA0LF_1LE0LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6275_20 : ~halts (TM_from_str "1RB0LC_1LB1RA_---0RD_1RE1RD_1LF1LC_0LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_---0LD_1LE1LD_1RF1RC_0RA0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_21 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0LD1RA_0RB1LF_0LG0LB_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0RD1LA_0LB1RF_0RG0RB_1LC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_22 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RB_0LD1LE_0LB0RC_0LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LB_0RD1RE_0RB0LC_0RA0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_23 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_1LE0LB_1RA0LA_1LG1RE_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1RD_1RE0RB_1LA0RA_1RG1LE_0LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6275_24 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE1LD_0LB0RD_1LA1RC_---1LG_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE1RD_0RB0LD_1RA1LC_---1RG_0LG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
