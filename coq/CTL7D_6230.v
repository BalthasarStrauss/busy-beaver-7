(* CTL7D_6230.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6230) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6230_00 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_0RC0LF_0RF1RG_1RC1LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LA0RD_0LC0RF_0LF1LG_1LC1RD_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6230_01 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_0LF0LA_0RC0RE_1LG0RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LE_0RF0RA_0LC0LE_1RG0LA_0RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6230_02 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0RF_1LD1LA_0RB0RE_0LF1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD0LF_1RD1RA_0LB0LE_0RF1LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6230_03 : ~halts (TM_from_str "1RB1RF_0LC0RF_0LD1LC_1LE0RG_1RA---_1RA0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LF_0RD1RC_1RE0LG_1LA---_1LA0RG_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6230_04 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RG0LD_1LE1RC_0RA0LB_1RE---_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LF_1LG0RD_1RE1LC_0LA0RB_1LE---_1RC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6230_05 : ~halts (TM_from_str "1RB1RF_1LC---_0RF1LD_1LE0LG_0LC0RF_1RE1RA_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LF1RD_1RE0RG_0RC0LF_1LE1LA_1LD0RD") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6230_06 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RD1LB_---0RE_1RA1LE_0RG1RF_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LD1RB_---0LE_1LA1RE_0LG1LF_1LE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6230_07 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LE0LD_0RA1LG_---1LF_0RD0RA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RE0RD_0LA1RG_---1RF_0LD0LA_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
