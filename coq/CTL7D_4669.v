(* CTL7D_4669.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4669) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4669_00 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC1RC_0RG1RF_1LB1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RD1RA_0RC1LC_0LG1LF_1RB1LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4669_01 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LB1LD_1RE0RG_---1RA_0RG0LB_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1RB1RD_1LE0LG_---1LA_0LG0RB_0LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4669_02 : ~halts (TM_from_str "1RB1RG_0LC1LC_1LD1RD_1LE0RD_1LB0LF_1RF1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RC_1RD1LD_1RE0LD_1RB0RF_1LF1LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4669_03 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LE0LD_1RD1RA_0LF1LF_1LB1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1RE0RD_1LD1LA_0RF1RF_1RB1LB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4669_04 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_1LA1LD_1RA0RF_1RE1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RC_1RA1RD_1LA0LF_1LE1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4669_05 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LB_1LE1RA_0RC0LE_1RA1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD0RB_1RE1LA_0LC0RE_1LA1RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4669_06 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
