(* CTL7D_015.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 15) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_015_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_---1LD_1RE1LB_0RF1LE_1RA0LE_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---1RD_1LE1RB_0LF1RE_1LA0RE_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_015_01 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RF0LD_1LE0LC_1LB1LE_0RA0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_0LF0RD_1RE0RC_1RB1RE_0LA0LD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_015_02 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RF0LD_0LE0LC_1RC---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LF0RD_0RE0RC_1LC---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_015_03 : ~halts (TM_from_str "1RB1RF_1RC0LG_0LD1LF_1LE1LD_1RA0LE_0RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_0RD1RF_1RE1RD_1LA0RE_0LA1LF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_015_04 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LF0LD_1RE1LF_1RA0RC_1LA1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_1RF0RD_1LE1RF_1LA0LC_1RA1RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_015_05 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RD0LB_1RE0LC_0RA0RE_1LC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1LD0RB_1LE0RC_0LA0LE_1RC---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_015_06 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LD_1LC0LE_1LB0RF_1RA1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0RD_1RC0RE_1RB0LF_1LA1RC_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_015_07 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LD_1LC0LE_1LB0RF_1RA1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD0RD_1RC0RE_1RB0LF_1LA1RC_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_015_08 : ~halts (TM_from_str "1RB1RG_1LB1RC_1LD1LC_1LE0LC_1RF0RA_1LG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_015_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0LD_0LE0LC_1RA0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0RD_0RE0RC_1LA0RF_1RE1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
