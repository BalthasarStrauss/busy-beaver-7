(* CTL7D_6203.v — 11 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6203) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6203_00 : ~halts (TM_from_str "1RB1RA_1RC0LB_0RD1LC_0RE0RG_0RF1RF_1LF1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_0LD1RC_0LE0LG_0LF1LF_1RF1RB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6203_01 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LD0RC_1LG1LB_1LF---_1RG0RA_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_1RD0LC_1RG1RB_1RF---_1LG0LA_0RD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6203_02 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB1RD_1LE0RC_1RD0LF_0LG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB1LD_1RE0LC_1LD0RF_0RG---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6203_03 : ~halts (TM_from_str "1RB1RC_0RC1LB_0LD0RG_1LE0RC_1RF0LE_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RB_0RD0LG_1RE0LC_1LF0RE_1LG---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6203_04 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LG1LD_0LE0LD_0RA1LB_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0RG1RD_0RE0RD_0LA1RB_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6203_05 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RD0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LD0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6203_06 : ~halts (TM_from_str "1RB1RD_1RC0LA_0RD0RC_0RE0LG_1LF---_0LF1RB_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_0LD0LC_0LE0RG_1RF---_0RF1LB_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6203_07 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD0LA_1LB---_0RF0RE_0RD0LG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1LD0RA_1RB---_0LF0LE_0LD0RG_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6203_08 : ~halts (TM_from_str "1RB1RF_0LC0LD_---1LA_1LF1LE_1RF0LB_0RF1RG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_---1RA_1RF1RE_1LF0RB_0LF1LG_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6203_09 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD---_0LD1RA_1LG1LA_1LA0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1RD---_0RD1LA_1RG1RA_1RA0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6203_10 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RE1LD_1LC0LF_---1RD_0RA1RB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1LE1RD_1RC0RF_---1LD_0LA1LB_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
