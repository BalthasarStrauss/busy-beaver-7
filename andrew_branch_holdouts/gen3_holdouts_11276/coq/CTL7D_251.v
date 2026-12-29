(* CTL7D_251.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 251) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0RG1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0LG1RC_1RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0RG1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0LG1RC_1RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0RG1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0LG1RC_1RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0RG1LC_1LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0LG1RC_1RG---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0RG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0LG1RC_1LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0RG1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0LG1RC_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0RG1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0LG1RC_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0RG1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0LG1RC_1LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_0RG1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_0LG1RC_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0RG---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_16 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_17 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_18 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_19 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_0LF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_1RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_251_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RA1LE_1RE0LC_1LG1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF1RD_1LA1RE_1LE0RC_1RG1RC_1RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
