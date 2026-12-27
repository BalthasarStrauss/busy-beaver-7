(* CTL7D_6040.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6040) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6040_00 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LE1LD_0LE0LD_0RF1RA_0RA1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1RE1RD_0RE0RD_0LF1LA_0LA1LD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6040_01 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RE0LD_0LC1LC_1LA0RG_---1LB_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0LE0RD_0RC1RC_1RA0LG_---1RB_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6040_02 : ~halts (TM_from_str "1RB1RG_1LC1LF_1LE0LD_1LB1LB_0RF---_0LC0RA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1RE0RD_1RB1RB_0LF---_0RC0LA_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6040_03 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LE0LD_1RA0LC_0LF0RC_0RD0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RE0RD_1LA0RC_0RF0LC_0LD0LF_0RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6040_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RE0LD_0LC0LB_1LA0RF_0RA1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LE0RD_0RC0RB_1RA0LF_0LA1RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6040_05 : ~halts (TM_from_str "1RB1RG_1RC---_0RD1LE_0LE0RF_1LC0LE_1RE1RA_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0LD1RE_0RE0LF_1RC0RE_1LE1LA_0LF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6040_06 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0LE_0RF0LC_0LD0RA_1LG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0RE_0LF0RC_0RD0LA_1RG0LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6040_07 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD---_1LF1LE_0RG1LD_1RA0LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD---_1RF1RE_0LG1RD_1LA0RD_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
