(* CTL7D_2309.v — 14 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2309) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2309_00 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RD0LB_0LD1LE_0RA1RF_1RD0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1LD0RB_0RD1RE_0LA1LF_1LD0LC_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2309_01 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RE1LD_0RB1LF_1RA0RC_1RE1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LE1RD_0LB1RF_1LA0LC_1LE1LG_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2309_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF0RD_1LA0LE_0RC---_0LD1RG_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF0LD_1RA0RE_0LC---_0RD1LG_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2309_03 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RD1LD_0LE0LD_0RF1RA_1RF0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LD1RD_0RE0RD_0LF1LA_1LF0LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2309_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_---0LD_1LE0LE_1RF1LD_1RE0RA_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_---0RD_1RE0RE_1LF1RD_1LE0LA_0LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2309_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LC_1LA1LD_0RF1LB_1RD---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RC_1RA1RD_0LF1RB_1LD---_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2309_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LC_0LE1RE_1RF1LF_1RA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RC_0RE1LE_1LF1RF_1LA0RE_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2309_07 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD0LC_0LB1LE_0RF1RF_1RA1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD0RC_0RB1RE_0LF1LF_1LA1LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2309_08 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LF1LD_1LE0RA_0LB---_1RG1LB_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1RF1RD_1RE0LA_0RB---_1LG1RB_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2309_09 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_0RF1RE_1RB---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_0LF1LE_1LB---_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2309_10 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1LE1LD_0LF0RG_1RA---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_1RE1RD_0RF0LG_1LA---_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2309_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_1LC1RB_1LB1LF_0LB0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0RE_1RC1LB_1RB1RF_0RB0RC_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2309_12 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LE_1RC1LE_1RF0LD_1RB1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RE_1LC1RE_1LF0RD_1LB1RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2309_13 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LD1LC_1RE0LC_0RF---_0RA1RF_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_0RD1RC_1LE0RC_0LF---_0LA1LF_0RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
