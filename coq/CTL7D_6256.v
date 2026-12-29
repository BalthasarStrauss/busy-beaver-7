(* CTL7D_6256.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6256) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6256_00 : ~halts (TM_from_str "1RB1RE_0LC1RD_0LF1RD_0RE---_1LC0RD_1LG1LA_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LD_0RF1LD_0LE---_1RC0LD_1RG1RA_0RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6256_01 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC1RD_1RA0RE_1LF---_0RG0RF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC1LD_1LA0LE_1RF---_0LG0LF_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6256_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD0LB_0RE1RF_---0RA_1LF1LB_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1RD0RB_0LE1LF_---0LA_1RF1RB_0RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6256_03 : ~halts (TM_from_str "1RB1RF_1RC0LE_0LD0LC_0LG1RE_1LE1LA_0RB0RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0RD0RC_0RG1LE_1RE1RA_0LB0LF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6256_04 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LD0RA_1LE0LD_1LA1LF_---0LC_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1RD0LA_1RE0RD_1RA1RF_---0RC_0LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6256_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RF0LD_1LE1RE_0LC0RD_0RB1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LF0RD_1RE1LE_0RC0LD_0LB1LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6256_06 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD---_1LE1LD_1RF1RB_1LG0LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD---_1RE1RD_1LF1LB_1RG0RF_1LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
