(* CTL7D_4309.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4309) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_00 : ~halts (TM_from_str "1RB1LD_1LC1RC_1RE0RA_0LE1LG_0RB1LF_---1LA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_1LE0LA_0RE1RG_0LB1RF_---1RA_1LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_01 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LA0LA_0RB0RF_1RG1LF_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RA0RA_0LB0LF_1LG1RF_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_02 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LA0LA_0RB0RF_1RG1LF_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RA0RA_0LB0LF_1LG1RF_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_03 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD0RG_1RE0LF_1LA0RA_1LA1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1LD0LG_1LE0RF_1RA0LA_1RA1RF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_04 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RB_0RF0LA_1RB1RB_1LG0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LB_0LF0RA_1LB1LB_1RG0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_05 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RE_0RB0LA_1RC0LA_1LG1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LE_0LB0RA_1LC0RA_1RG1LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_06 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RE_0RB0LA_1RC0LA_1LG1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LE_0LB0RA_1LC0RA_1RG1LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_07 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LA0LC_1RF0RG_1RD0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RA0RC_1LF0LG_1LD0RA_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_08 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1RF_0LE0LA_1LB0LE_0RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1LF_0RE0RA_1RB0RE_0LE1LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_09 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA0RG_1RE1LA_0RC1RF_0RF0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA0LG_1LE1RA_0LC1LF_0LF0RC_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_10 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA0RG_1RE1LA_0RC1RF_0RF0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA0LG_1LE1RA_0LC1LF_0LF0RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1LC1LC_0LG0RF_---1RB_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1RC1RC_0RG0LF_---1LB_0RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LA0LA_0RF1RA_---0RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_1RA0RA_0LF1LA_---0LG_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_0LE1RB_1LF1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_0RE1LB_1RF1LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0RD_1LA1LE_0LF1RF_---0LA_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD0LD_1RA1RE_0RF1LF_---0RA_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_15 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RG_1RE0LD_1LF1LC_1RE1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LG_1LE0RD_1RF1RC_1LE1RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_16 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LC_1RC0LA_1RF0RG_0RC---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0RC_1LC0RA_1LF0LG_0LC---_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_17 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LC_1RC0LA_1RF0RG_0RC---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0RC_1LC0RA_1LF0LG_0LC---_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_18 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD---_0LD0RE_1LF0LB_0LG0LE_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0LD---_0RD0LE_1RF0RB_0RG0RE_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4309_19 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LD0RD_1RE0LD_1LA0LA_0RG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_0RD0LD_1LE0RD_1RA0RA_0LG1LB_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4309_20 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LD0RD_1RE1RG_1LA0LA_0RG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_0RD0LD_1LE1LG_1RA0RA_0LG1LB_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_21 : ~halts (TM_from_str "1RB1LE_0LC1LF_---1LD_0LE1RG_1LA1LB_0RA1RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_---1RD_0RE1LG_1RA1RB_0LA1LG_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_22 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LD_1RE0LC_1RF0RD_1LC0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0RD_1LE0RC_1LF0LD_1RC0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_23 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RB_0LF0LA_1LB---_1RA1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA1LB_0RF0RA_1RB---_1LA1RG_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4309_24 : ~halts (TM_from_str "1RB1LE_0RC1RA_0LD0RE_1LA0RG_0LA0RF_0RD0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_0RD0LE_1RA0LG_0RA0LF_0LD0RE_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
