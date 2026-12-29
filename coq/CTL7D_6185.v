(* CTL7D_6185.v — 15 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6185) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_00 : ~halts (TM_from_str "1RB1RE_0LC0RF_0LE1LD_1RA---_1LB0RD_0RG1LF_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_0RE1RD_1LA---_1RB0LD_0LG1RF_1RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_01 : ~halts (TM_from_str "1RB1RE_0LC0RF_0LE1LD_1RA---_1LB0RD_1RG0RF_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_0RE1RD_1LA---_1RB0LD_1LG0LF_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_02 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LC1LD_1LE1RB_1LF---_0LG0LA_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_1RC1RD_1RE1LB_1RF---_0RG0RA_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_03 : ~halts (TM_from_str "1RB1RF_0LC---_0LD0RC_1LE0RA_0RA1LG_0RG1RA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0RD0LC_1RE0LA_0LA1RG_0LG1LA_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_04 : ~halts (TM_from_str "1RB1RF_0LC1LF_0LD1LC_0RE0RB_0RA---_1RG0LB_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RF_0RD1RC_0LE0LB_0LA---_1LG0RB_0RF1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_05 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LD1LC_1LE0LB_1RA0RA_0RA0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LG_0RD1RC_1RE0RB_1LA0LA_0LA0LF_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_06 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD---_0LD1RA_1LE1LD_1LG0LE_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD---_0RD1LA_1RE1RD_1RG0RE_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_07 : ~halts (TM_from_str "1RB1RF_1LC0LE_0LD0LC_0RE0LB_0RF0RF_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0RD0RC_0LE0RB_0LF0LF_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_08 : ~halts (TM_from_str "1RB1RF_1LC0RC_1LD0RC_0LE1LG_0RF0LB_1RD1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1RD0LC_0RE1RG_0LF0RB_1LD1LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_09 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LC_1RE0RG_1RF1RD_1LA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD0RC_1LE0LG_1LF1LD_1RA1LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_10 : ~halts (TM_from_str "1RB1RG_0RC0RD_1RD1LG_1LE0RB_0RA0LF_0LF1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1LD1RG_1RE0LB_0LA0RF_0RF1LA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_11 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RA1LD_1LE0LD_0RE0RF_1RD0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LA1RD_1RE0RD_0LE0LF_1LD0RC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6185_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LD_1LE1RC_1RB0LE_0RA---_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LD0RD_1RE1LC_1LB0RE_0LA---_0LB1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_13 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD0RF_0RA0LE_0LE1RB_0RB0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RG_1RD0LF_0LA0RE_0RE1LB_0LB0LC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6185_14 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LC0RD_0RC0LE_1LE0LF_1RA1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RC0LD_0LC0RE_1RE0RF_1LA1RA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
