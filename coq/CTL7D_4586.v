(* CTL7D_4586.v — 12 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4586) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4586_00 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RA1LC_0RC1RE_1RA0LF_0RA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LG_1LA1RC_0LC1LE_1LA0RF_0LA1RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4586_01 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RE0RA_0LB---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LE0LA_0RB---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4586_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RF_1RA0LE_0RB1LF_1LD0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LF_1LA0RE_0LB1RF_1RD0RD_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4586_03 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RD_1LE1RD_1RA0LF_0RE1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LD_1RE1LD_1LA0RF_0LE1RG_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4586_04 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LB1RC_1LE0LB_1RF0RD_1RG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RB1LC_1RE0RB_1LF0LD_1LG0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4586_05 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC1RE_1RG0RF_0RB1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RD1RA_0RC1LE_1LG0LF_0LB1RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4586_06 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC1RE_1RG1RF_1LB1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RD1RA_0RC1LE_1LG1LF_1RB1LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4586_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_---1LD_1LE1LB_0RF1LE_1RA0LE_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---1RD_1RE1RB_0LF1RE_1LA0RE_1RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4586_08 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RE1LD_0LB1LE_0LG0RA_1RA0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LE1RD_0RB1RE_0RG0LA_1LA0RB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4586_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LC_0RA1LD_---0RB_1RG0LA_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RC_0LA1RD_---0LB_1LG0RA_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4586_10 : ~halts (TM_from_str "1RB1RG_0LC---_0RD0RC_1LE1RD_1RE0LF_1RA1LF_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0LD0LC_1RE1LD_1LE0RF_1LA1RF_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4586_11 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD1RC_0RC1LE_1LF0LD_1RA0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD1LC_0LC1RE_1RF0RD_1LA0LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
