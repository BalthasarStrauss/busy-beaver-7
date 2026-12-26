(* CTL7D_2151.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2151) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_00 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RA_1LE0RB_1LF1LD_1LB1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD1LA_1RE0LB_1RF1RD_1RB1LE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2151_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RF_1LE1RA_0LB0LE_0RB0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD1LF_1RE1LA_0RB0RE_0LB0RA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2151_02 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RF_1LE1RA_0LB0LE_0RB0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD1LF_1RE1LA_0RB0RE_0LB0LE_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2151_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RF_1LE1RA_0LB0LE_0RB0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD1LF_1RE1LA_0RB0RE_0LB0LE_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_04 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0LE_0RA1LB_1LE1LF_1LD---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0RE_0LA1RB_1RE1RF_1RD---_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2151_05 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RA_1LF0RE_1RD1RF_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LA_1RF0LE_1LD1LF_0LA0RC_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_0LB1LB_1RF---_1RA1LF_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_0RB1RB_1LF---_1LA1RF_0LF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_0LB1LB_1RF---_1RA1LF_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_0RB1RB_1LF---_1LA1RF_0LF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_0LB1LB_1RF---_1RA1LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_0RB1RB_1LF---_1LA1RF_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_0LF1LA_0RC---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_0RF1RA_0LC---_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_10 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_0LF1LA_0RC---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_0RF1RA_0LC---_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_11 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_0LF1LA_0RC---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_0RF1RA_0LC---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_0LF1LA_0RC---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_0RF1RA_0LC---_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_0RF1LA_---1LC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_0LF1RA_---1RC_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_14 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_0RF1LA_---1LC_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_0LF1RA_---1RC_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_15 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_0RF1LA_---1LC_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_0LF1RA_---1RC_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_16 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_0RF1LA_---1LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_0LF1RA_---1RC_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_17 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_1LF1LA_1RA---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_1RF1RA_1LA---_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_18 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_1LF1LA_1RA---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_1RF1RA_1LA---_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_19 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_1LF1LA_1RA---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_1RF1RA_1LA---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_20 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_1LF1LA_1RA---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_1RF1RA_1LA---_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_21 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_1LF1LA_1RC---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_1RF1RA_1LC---_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_22 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_1LF1LA_1RC---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_1RF1RA_1LC---_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_23 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_1LF1LA_1RC---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_1RF1RA_1LC---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2151_24 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1RE_1LE1LD_1LF1LA_1RC---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1LE_1RE1RD_1RF1RA_1LC---_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
