(* CTL7D_6128.v — 11 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6128) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6128_00 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0RF_1RA0RG_0LF1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0LF_1LA0LG_0RF1RE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6128_01 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LD1LC_0RE0LC_0RA1RE_---1RG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RD1RC_0LE0RC_0LA1LE_---1LG_1LC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6128_02 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD---_1LD1LA_0RF0LA_0LA0RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD---_1RD1RA_0LF0RA_0RA0LG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6128_03 : ~halts (TM_from_str "1RB1RF_0LC---_0LD0RC_1LE0RD_0RA1LG_0RG1RA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0RD0LC_1RE0LD_0LA1RG_0LG1LA_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6128_04 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD1RC_0RF1LE_1RE1LB_0RG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1RD1LC_0LF1RE_1LE1RB_0LG0LA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6128_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LE0LF_1RB1LB_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_1RE0RF_1LB1RB_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6128_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LE1LF_1RB1LB_0LB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_1RE1RF_1LB1RB_0RB1RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6128_07 : ~halts (TM_from_str "1RB1RF_1RC0LC_1RD1RA_1LE1LA_0LD1LC_1LG0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1LD1LA_1RE1RA_0RD1RC_1RG0LF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6128_08 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD1RE_0LA1LD_---0RC_1RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_0RD1LE_0RA1RD_---0LC_1LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6128_09 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0RC_1RE0LE_1LE1LF_1RD1RA_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0LD0LC_1LE0RE_1RE1RF_1LD1LA_0LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6128_10 : ~halts (TM_from_str "1RB1RG_1LC0RB_1RE0LD_0RC0LC_0LE1RF_1RA0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1LE0RD_0LC0RC_0RE1LF_1LA0LA_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
