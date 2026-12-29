(* CTL7D_218.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 218) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE0LG_1LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_01 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE0LG_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE0LG_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_03 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE0LG_1LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_04 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE0LG_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_05 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_0RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_07 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_0RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_08 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_0RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_0RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_10 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_0LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_0LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_0LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_0LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_15 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_1RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_16 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_17 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_1RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_18 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_1RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_19 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_1RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_20 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_21 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_22 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_1LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_218_23 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_1LB0LD_0RD0RF_0RE1LG_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_218_24 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LE1RD_1LG0RC_1LF---_0RA0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0RE1LD_1RG0LC_1RF---_0LA0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
