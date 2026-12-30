(* CTL7D_077.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 77) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0LG_1RA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0RG_1LA0RF_---1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0LG_1RA0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0RG_1LA0RF_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0LG_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0RG_1LA0RF_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0LG_1RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0RG_1LA0RF_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0LG_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0RG_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0LG_1RA0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0RG_1LA0RF_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_0RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_0RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_0RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_0RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_0LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_0LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_0LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_0LF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_1RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_1RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_1RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_1RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_1LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_077_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF0RG_1RA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF0LG_1LA0RF_1LF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
