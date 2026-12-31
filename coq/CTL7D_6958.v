(* CTL7D_6958.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6958) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6958_00 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LB1RC_1RA1LD_---1RF_1RG0LB_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RB1LC_1LA1RD_---1LF_1LG0RB_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6958_01 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LF_0LA1LG_1LC1RA_0RE0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RF_0RA1RG_1RC1LA_0LE0RB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6958_02 : ~halts (TM_from_str "1RB1RE_0RC0RE_1RD1LG_1LA0LC_1RA1LF_---0LD_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_1LD1RG_1RA0RC_1LA1RF_---0RD_0RF1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6958_03 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD1LA_1LE1RB_1RA---_1LC0LF_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_0LD1RA_1RE1LB_1LA---_1RC0RF_1LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6958_04 : ~halts (TM_from_str "1RB1RF_1LC---_1LE1LD_0LC1LC_0RA0LG_1RE0RA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RE1RD_0RC1RC_0LA0RG_1LE0LA_0RF1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6958_05 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LG0LD_1RE1LD_1LA0RB_1LD1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0RG0RD_1LE1RD_1RA0LB_1RD1LA_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6958_06 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0LG_1LE1LD_1RF0LC_1LB1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0RG_1RE1RD_1LF0RC_1RB1LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
