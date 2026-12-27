(* CTL7D_3896.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3896) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3896_00 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0LC_1RE1RF_1LC1LE_---0RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD0RC_1LE1LF_1RC1RE_---0LG_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3896_01 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0LC_1RE1RF_1LC1LE_---0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD0RC_1LE1LF_1RC1RE_---0LG_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3896_02 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1LE_1LE0LC_1RF0LD_1RA0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1RE_1RE0RC_1LF0RD_1LA0LE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3896_03 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LA_1RE1LB_1LC0RA_0LE1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD1RA_1LE1RB_1RC0LA_0RE1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3896_04 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD0LG_1LD1LE_0LF0RD_1RA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_0RD0RG_1RD1RE_0RF0LD_1LA1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3896_05 : ~halts (TM_from_str "1RB1RG_1RC1LG_1RD---_1LE0RF_1LF0LE_1LG1LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RG_1LD---_1RE0LF_1RF0RE_1RG1RF_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3896_06 : ~halts (TM_from_str "1RB1RG_1RC1RG_0RD1LC_1RE0LE_1LF---_1RA0LA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_0LD1RC_1LE0RE_1RF---_1LA0RA_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
