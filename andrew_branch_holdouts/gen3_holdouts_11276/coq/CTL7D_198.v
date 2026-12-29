(* CTL7D_198.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 198) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_00 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_01 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_05 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_198_06 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_0LF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_198_07 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_0LG---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_08 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_09 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_10 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_11 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_13 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_14 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_15 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_16 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_17 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_18 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_19 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0RG1RB_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_0LG1LB_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_20 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_21 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_22 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_23 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_198_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_1LG1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LE_0RA0RB_1LF1LD_1RG1LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
