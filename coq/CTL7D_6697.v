(* CTL7D_6697.v — 12 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6697) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6697_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LD0LC_0RE1RA_0RA1RF_1LG0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RD0RC_0LE1LA_0LA1LF_1RG0LB_---1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6697_01 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD---_1LE0LE_1LA0LD_1RA1LF_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD---_1RE0RE_1RA0RD_1LA1RF_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6697_02 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LD0LD_0LE0LC_0RF1LD_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_1RD0RD_0RE0RC_0LF1RD_1LG---_0LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6697_03 : ~halts (TM_from_str "1RB1RC_0RC1RE_1RD0RA_1LB1RG_---0LF_1LB1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1LD0LA_1RB1LG_---0RF_1RB1RF_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6697_04 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LA1LD_0LE0RB_1LF0RG_0LG---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RA1RD_0RE0LB_1RF0LG_0RG---_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6697_05 : ~halts (TM_from_str "1RB1RD_0RC0RE_1LD1RD_0LE0RG_1RF0LD_0LF1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LE_1RD1LD_0RE0LG_1LF0RD_0RF1LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6697_06 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LG0RA_1LE0LE_0LG1LF_1LA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RG0LA_1RE0RE_0RG1RF_1RA1RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6697_07 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1LE_0LE1LD_1RB0RA_---0LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1RE_0RE1RD_1LB0LA_---0RG_0RA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6697_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RG0LD_0LE0RA_1RA1LE_1RA0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LG0RD_0RE0LA_1LA1RE_1LA0LC_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6697_09 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0LD_0LE1LC_1RA0RC_1RG1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0RD_0RE1RC_1LA0LC_1LG1LB_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6697_10 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RB0RB_1LE0RF_1LC0LB_1RA---_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LB0LB_1RE0LF_1RC0RB_1LA---_0LD1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6697_11 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0RD_---1LB_0RF0LG_1RA0LB_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RE0LD_---1RB_0LF0RG_1LA0RB_0RD0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
