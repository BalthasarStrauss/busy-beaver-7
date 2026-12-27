(* CTL7D_4689.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4689) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4689_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_---1LD_0LE1LB_0RF1LE_1RA0LE_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---1RD_0RE1RB_0LF1RE_1LA0RE_1RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4689_01 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RF_1RE1LD_1RA1LA_1RE0LG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0RD0LF_1LE1RD_1LA1RA_1LE0RG_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4689_02 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RE_0LA1LD_0RA1LE_1RA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0LE_0RA1RD_0LA1RE_1LA0RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4689_03 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LB_1LA0LB_0RA1RF_1LC0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_0RD1RB_1RA0RB_0LA1LF_1RC0LE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4689_04 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1LD_1LE1LC_1RF0LE_1LA1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD1RD_1RE1RC_1LF0RE_1RA1LF_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4689_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_1RC1RA_1RD0LC_0RA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_1LC1LA_1LD0RC_0LA0RF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4689_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LE1RD_0LF1RC_0RF0LE_1RA1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RE1LD_0RF1LC_0LF0RE_1LA1LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4689_07 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LD_1LE1LC_1RF0LE_1LA1RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD1RD_1RE1RC_1LF0RE_1RA1LF_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4689_08 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4689_09 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1LE_0LC1LB_1RG1RF_1LC0RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1RE_0RC1RB_1LG1LF_1RC0LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
