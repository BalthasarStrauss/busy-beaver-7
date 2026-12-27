(* CTL7D_4581.v — 15 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4581) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_00 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RB_1LE1RD_1RA1LG_---1LA_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LB_1RE1LD_1LA1RG_---1RA_0LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD1LC_0RB0LF_1RC1LA_0LA1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD1RC_0LB0RF_1LC1RA_0RA1RD_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_02 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RB_0LG1LE_---1LF_0LA1LD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1LB_0RG1RE_---1RF_0RA1RD_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_03 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LE_1RD0RA_0RD0LF_0LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1RE_1LD0LA_0LD0RF_0RG0RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_04 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LE_1RD0RA_0RD0LF_1LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1RE_1LD0LA_0LD0RF_1RG0RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RD0LC_1RA1RF_1LD1LF_1LB1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LD0RC_1LA1LF_1RD1RF_1RB1LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_06 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE0RG_1LE1LF_1LE0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE0LG_1RE1RF_1RE0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_07 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE1LD_0LE0LC_1RF1LG_1RE---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE1RD_0RE0RC_1LF1RG_1LE---_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_08 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_0RC1LE_1LF0LD_1LG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_0LC1RE_1RF0RD_1RG0LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_09 : ~halts (TM_from_str "1RB1RC_1LC1LB_1LD1RA_0RE0LD_1RA1RF_1RC1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1RD1LA_0LE0RD_1LA1LF_1LC1LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_10 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD1LB_0RE1LF_1RG0RA_0LD1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD1RB_0LE1RF_1LG0LA_0RD1LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_11 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD1RA_1LB1LE_1LF0LD_0RG0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD1LA_1RB1RE_1RF0RD_0LG0LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_12 : ~halts (TM_from_str "1RB1RD_1LB1RC_1RG0LA_0RE0LB_0RF0RD_1LF1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1LC_1LG0RA_0LE0RB_0LF0LD_1RF1RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_13 : ~halts (TM_from_str "1RB1RF_1LC0RG_---1LD_1LE1LB_0RF1LE_1RA0LE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---1RD_1RE1RB_0LF1RE_1LA0RE_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4581_14 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LC0RD_0RC0LE_1LE0LF_1RA1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RC0LD_0LC0RE_1RE0RF_1LA1LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
