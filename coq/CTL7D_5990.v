(* CTL7D_5990.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5990) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5990_00 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD0LG_0RE1LC_0RF1RA_---0RC_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD0RG_0LE1RC_0LF1LA_---0LC_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5990_01 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LD1LC_0RE1RG_0RF1RD_---1LD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RD1RC_0LE1LG_0LF1LD_---1RD_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5990_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_0LC0RD_0RF1LC_1RA---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE0RD_0RC0LD_0LF1RC_1LA---_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5990_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0RD_---1LB_0RA1LE_1RA1RA_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE0LD_---1RB_0LA1RE_1LA1LA_1LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5990_04 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD0RF_1LE0LD_0LA0LD_1RA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD0LF_1RE0RD_0RA0RD_1LA0RG_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5990_05 : ~halts (TM_from_str "1RB1RG_1RC1LA_1RD0RF_0RE1RG_1LF0RA_1RD---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RA_1LD0LF_0LE1LG_1RF0LA_1LD---_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5990_06 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RE_0RC0LB_1RF0LA_---0RA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB0LE_0LC0RB_1LF0RA_---0LA_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
