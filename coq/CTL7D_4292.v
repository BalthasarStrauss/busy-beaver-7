(* CTL7D_4292.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4292) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4292_00 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RD1LC_1RE0RE_1RA0LF_1LF0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RF_1LD1RC_1LE0LE_1LA0RF_1RF0RC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4292_01 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0RB_1LB0RA_1LF1RA_0LB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0LB_1RB0LA_1RF1LA_0RB0RF_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4292_02 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD1RB_1RE0RD_1RF0LC_1LA0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD1LB_1LE0LD_1LF0RC_1RA0RF_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4292_03 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1RE0LE_0RF1LG_1LA1RE_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_1LE0RE_0LF1RG_1RA1LE_1RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4292_04 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD0LC_0RE1LB_---0LF_1RG1LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD0RC_0LE1RB_---0RF_1LG1RG_1RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4292_05 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA0RA_0RA1LF_0LG---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA0LA_0LA1RF_0RG---_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4292_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA0LD_1LE---_0LC0LB_0RC1RD_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0LA0RD_1RE---_0RC0RB_0LC1LD_0LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4292_07 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LF_1RE0RC_1LC0LA_1LC0LG_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RF_1LE0LC_1RC0RA_1RC0RG_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4292_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0LF_1RE1RG_1LB0LB_---0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD0RF_1LE1LG_1RB0RB_---0LG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4292_09 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0LF_1RE1RG_1LB0LB_---0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD0RF_1LE1LG_1RB0RB_---0LG_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
