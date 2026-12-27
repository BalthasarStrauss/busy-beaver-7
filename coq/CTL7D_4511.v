(* CTL7D_4511.v — 11 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4511) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4511_00 : ~halts (TM_from_str "1RB1RA_1LC0RD_---1LA_1RB1LE_0LF1LG_1LA1LE_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_---1RA_1LB1RE_0RF1RG_1RA1RE_1RB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4511_01 : ~halts (TM_from_str "1RB1RA_1RC---_1RD1RA_0LE0RD_0LF1LF_1RG1LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1LD1LA_0RE0LD_0RF1RF_1LG1RG_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4511_02 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RA_0RC0LE_1LF0RE_0LD0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD1LA_0LC0RE_1RF0LE_0RD0LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4511_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RD0LC_0LE---_1LF0LB_1LG1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LD0RC_0RE---_1RF0RB_1RG1RA_1LE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4511_04 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD0RD_1RG0LA_0LF0LB_1LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_1RD0LD_1LG0RA_0RF0RB_1RA1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4511_05 : ~halts (TM_from_str "1RB1RF_1LB0LC_0RC1RD_1RE---_0RF0RG_1LG0RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0RC_0LC1LD_1LE---_0LF0LG_1RG0LC_0RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4511_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1LE1LB_0RB---_0RC0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1RE1RB_0LB---_0LC0LG_0LD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4511_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_0LE1LA_0RA1LG_1LD0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_0RE1RA_0LA1RG_1RD0RB_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4511_08 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD0RF_1LE1LD_0RC0LB_0LG1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD0LF_1RE1RD_0LC0RB_0RG1LA_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4511_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1LA_0LE0LF_1RB1LD_0LA---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1RA_0RE0RF_1LB1RD_0RA---_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4511_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LF1LA_0RD1RE_1LE0LC_0RE0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RF1RA_0LD1LE_1RE0RC_0LE0RA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
