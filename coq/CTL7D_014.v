(* CTL7D_014.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 14) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_014_00 : ~halts (TM_from_str "1RB1RD_1LC1LD_0RE0LD_0LB1RG_1LF1RF_0RG---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_0LE0RD_0RB1LG_1RF1LF_0LG---_1LC0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_014_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD---_1LE0LD_1RA0LF_0RC1LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1LD---_1RE0RD_1LA0RF_0LC1RG_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_014_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD1LA_1LE1RA_0RC0LF_0LD0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1LD1RA_1RE1LA_0LC0RF_0RD0RE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_014_03 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_014_04 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC1RE_1RG1RF_1LB1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RD1RA_0RC1LE_1LG1LF_1RB1LA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_014_05 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LB1LD_1RF1RF_0RB0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LA0RD_1RB1RD_1LF1LF_0LB0LG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_014_06 : ~halts (TM_from_str "1RB1RE_1LC1LE_---1LD_1RE1LF_1LF0RA_1LD1LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_---1RD_1LE1RF_1RF0LA_1RD1RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_014_07 : ~halts (TM_from_str "1RB1RE_1RC---_0LD0RE_1RE1LD_1RG0LF_1RC1LF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RD0LE_1LE1RD_1LG0RF_1LC1RF_1LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_014_08 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1LE0RG_0LE0LA_1LE0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1RE0LG_0RE0RA_1RE0LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_014_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_1LB1LD_1RB---_0RG1RB_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_1RB1RD_1LB---_0LG1LB_1RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
