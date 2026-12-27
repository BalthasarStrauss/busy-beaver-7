(* CTL7D_5905.v — 12 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5905) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5905_00 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LC1LD_1RC0LE_0RA1LE_1RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RC1RD_1LC0RE_0LA1RE_1LG0LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5905_01 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LB_0RB0LE_0LF1LA_0RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0RB_0LB0RE_0RF1RA_0LA1RG_---0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5905_02 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD1RG_1LE0LD_0RF1LG_---0RA_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD1LG_1RE0RD_0LF1RG_---0LA_0RF1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5905_03 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RC1LD_0LB1LB_1LC0RF_---1RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_1LC1RD_0RB1RB_1RC0LF_---1LG_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5905_04 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RC1LD_1RE0LF_1RA0RE_0RE0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0LC1RD_1LE0RF_1LA0LE_0LE0RB_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5905_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RA0LD_1LE0RF_0LC0LE_0RB---_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LA0RD_1RE0LF_0RC0RE_0LB---_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5905_06 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RE1LD_0LC0LG_0RF1RA_---0RD_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_0LE1RD_0RC0RG_0LF1LA_---0LD_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5905_07 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LE0LD_0RB0LC_0RA0LF_---0RA_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0RE0RD_0LB0RC_0LA0RF_---0LA_1LB1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5905_08 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RE1LD_0LC0LG_0RF1RA_---0RD_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0LE1RD_0RC0RG_0LF1LA_---0LD_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5905_09 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RE0LD_0LC0LB_1LA0RF_0RA1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LE0RD_0RC0RB_1RA0LF_0LA1LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5905_10 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD1RB_0RC0LE_1RD1LF_0LE0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD1LB_0LC0RE_1LD1RF_0RE0RD_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5905_11 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD---_1LF1LE_0RG1LD_1RB0LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD---_1RF1RE_0LG1RD_1LB0RD_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
