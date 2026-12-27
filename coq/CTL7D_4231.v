(* CTL7D_4231.v — 12 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4231) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4231_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_---0LD_1LE1RG_0LF0LB_1RA0LD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_---0RD_1RE1LG_0RF0RB_1LA0RD_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4231_01 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LF1LD_0RE0RE_1RF0LB_0RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RF1RD_0LE0LE_1LF0RB_0LA0RC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4231_02 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0RC_0LE0RA_1RF0LF_0RB0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0LC_0RE0LA_1LF0RF_0LB0RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4231_03 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1RA_1LE0LD_0LF0LE_1RF0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1LA_1RE0RD_0RF0RE_1LF0LB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4231_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RA_1LE0LD_0LF1RA_0RB0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0LA_1RE0RD_0RF1LA_0LB0RD_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4231_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LC0LD_1RE0LE_1RF1LE_0LB0RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RC0RD_1LE0RE_1LF1RE_0RB0LC_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4231_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RB_1RE0LD_0RF0LA_0LC1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LB_1LE0RD_0LF0RA_0RC1LD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4231_07 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RD_1RA1LB_1RE0LF_1LC0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD1LD_1LA1RB_1LE0RF_1RC0LA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4231_08 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0LE0LD_0LF0RB_1LA1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LA_0RE0RD_0RF0LB_1RA1LB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4231_09 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD1LF_0RE0LD_1LB1RA_---0LC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD1RF_0LE0RD_1RB1LA_---0RC_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4231_10 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RC_1RB0LE_1LD0LF_1RF1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LC_1LB0RE_1RD0RF_1LF1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4231_11 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1LF_1RE0LD_1LF0RA_0LB1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD1RF_1LE0RD_1RF0LA_0RB1RC_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
