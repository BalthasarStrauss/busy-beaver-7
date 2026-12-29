(* CTL7D_6692.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6692) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6692_00 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA1LD_1LB1RE_0RG0RF_---0LE_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0LA1RD_1RB1LE_0LG0LF_---0RE_1LB0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6692_01 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1RC0LF_0RD0RG_1LA1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1LC0RF_0LD0LG_1RA1RC_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6692_02 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RE1RD_1RF1LA_---0RD_1LG1LF_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_0LE1LD_1LF1RA_---0LD_1RG1RF_1LC0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6692_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LG1RD_1LE0LC_---0LF_0RB1RB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RG1LD_1RE0RC_---0RF_0LB1LB_1LA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6692_04 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RD0LB_1RE0LC_1LB0RA_0RB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0LD0RB_1LE0RC_1RB0LA_0LB0LG_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6692_05 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD1LG_0RE1LE_1RC0RA_---0RB_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD1RG_0LE1RE_1LC0LA_---0LB_0RC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6692_06 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RA1LD_1LB0LF_1RE0RA_1LD0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_1LA1RD_1RB0RF_1LE0LA_1RD0RC_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6692_07 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LE0LD_1LC---_0LF1RF_1RG0LB_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_1RE0RD_1RC---_0RF1LF_1LG0RB_0LA1RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6692_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RD0LD_0LE0RF_1RA1LE_1RB---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LD0RD_0RE0LF_1LA1RE_1LB---_1LA0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
