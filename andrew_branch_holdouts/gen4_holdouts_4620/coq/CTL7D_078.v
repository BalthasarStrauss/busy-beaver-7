(* CTL7D_078.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 78) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1LG_1RA0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1RG_1LA0RF_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1RG_1RA0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1LG_1LA0RF_0RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1RG_1RA0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1LG_1LA0RF_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1RG_1RA0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1LG_1LA0RF_0RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1RG_1RA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1LG_1LA0RF_0RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1RG_1RA0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1LG_1LA0RF_0RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_078_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE0RD_1LE0RB_1LF1RG_1RA0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RE0LD_1RE0LB_1RF1LG_1LA0RF_0RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
