(* SBC7_11099.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11099) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_11099_00 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_0RE0RG_1LD0LF_1LG---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_0LE0LG_1RD0RF_1RG---_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11099_01 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_0RE0RG_1LD1LF_1LG---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_0LE0LG_1RD1RF_1RG---_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_11099_02 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_1LE0RE_1RA0LF_1LD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_1RE0LE_1LA0RF_1RD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_11099_03 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_1LE0RE_1RA0LF_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_1RE0LE_1LA0RF_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_11099_04 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_1LE0RE_1RA0LF_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_1RE0LE_1LA0RF_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_11099_05 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_1LE0RE_1RA0LF_1LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_1RE0LE_1LA0RF_1RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_11099_06 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_1LE0RE_1RA0LF_1LD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_1RE0LE_1LA0RF_1RD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_11099_07 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_1LE0RE_1RA0LF_1LD1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_1RE0LE_1LA0RF_1RD1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_11099_08 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_1LE0RE_1RA0LF_1LD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_1RE0LE_1LA0RF_1RD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11099_09 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LE_1RA0LF_0RF0RD_1LE1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RE_1LA0RF_0LF0LD_1RE1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11099_10 : ~halts (TM_from_str "1RB1RC_1LB1LC_0RA0LD_0RF0RE_1RA0LF_1LD1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0LA0RD_0LF0LE_1LA0RF_1RD1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11099_11 : ~halts (TM_from_str "1RB1RC_1LB1LC_0RD0LD_0RF0RE_1RA0LF_1LD1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0LD0RD_0LF0LE_1LA0RF_1RD1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11099_12 : ~halts (TM_from_str "1RB1RC_1LB1LC_0RD0RF_0LE0RA_1LF0RC_1RD0LG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_11099_13 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LA0LD_0RE0RG_1LD0LF_1LG---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RA0RD_0LE0LG_1RD0RF_1RG---_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11099_14 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LA0LD_0RE0RG_1LD1LF_1LG---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RA0RD_0LE0LG_1RD1RF_1RG---_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
