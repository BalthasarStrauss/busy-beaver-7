(* CTL7D_089.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 89) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RA0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RA1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RB0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RB0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RB1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RC0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RC0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RC1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RE0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RE0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RE0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RE1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RF0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_089_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0RF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
