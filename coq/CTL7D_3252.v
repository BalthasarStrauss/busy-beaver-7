(* CTL7D_3252.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3252) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3252_00 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF0LD_0LE0LC_0RB1LD_0RA1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LF0RD_0RE0RC_0LB1RD_0LA1LF_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3252_01 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LA_0LE0LD_1LF1LE_1RA1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RA_0RE0RD_1RF1RE_1LA1RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3252_02 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_0LE0LD_1RE1LC_0RE0RA_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_0RE0RD_1LE1RC_0LE0LA_0LC0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3252_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RF_1LE1RA_0LB0LE_0RB0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD1LF_1RE1LA_0RB0RE_0LB0LE_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3252_04 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LE_0LE1RF_1RA1LC_0RE0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1RE_0RE1LF_1LA1RC_0LE0RE_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3252_05 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0LE_1RA0LE_0RD1LC_0LD1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD0RE_1LA0RE_0LD1RC_0RD1LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3252_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0LE0LD_0LF0RG_1LA1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LA_0RE0RD_0RF0LG_1RA1LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3252_07 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD1RA_1LE0LD_1RF0LE_1RF0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD1LA_1RE0RD_1LF0RE_1LF0LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3252_08 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD1RE_0LC0RA_1LB0LF_1LE0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1LD1LE_0RC0LA_1RB0RF_1RE0LB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
