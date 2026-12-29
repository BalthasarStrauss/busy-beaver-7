(* SBC7_2236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2236_00 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LB_1RD1LE_---0RF_0RB1RG_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RB_1LD1RE_---0LF_0LB1LG_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2236_01 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LB_1RD1LE_---0RF_0RB1RG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RB_1LD1RE_---0LF_0LB1LG_1LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2236_02 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LB_1RD1LE_0RC0RF_0RG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RB_1LD1RE_0LC0LF_0LG1LE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2236_03 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LB_1RD1LE_0RG0RF_0RB1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RB_1LD1RE_0LG0LF_0LB1LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2236_04 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LB_1RD1LE_1RG0RF_0RB1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RB_1LD1RE_1LG0LF_0LB1LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2236_05 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LB_1RD1LE_1RG0RF_0RB1RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RB_1LD1RE_1LG0LF_0LB1LE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2236_06 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LB_1RD1LE_1RG0RF_0RB1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RB_1LD1RE_1LG0LF_0LB1LE_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2236_07 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LB_1RE1LE_0RF0RG_1LD---_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RB_1LE1RE_0LF0LG_1RD---_0LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2236_08 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LB_1RE1LE_1RF0RG_0RG---_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RB_1LE1RE_1LF0LG_0LG---_0LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2236_09 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LB_1RE1LE_1RF0RG_1LG---_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RB_1LE1RE_1LF0LG_1RG---_0LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2236_10 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LB_1RE1LE_1RF0RG_1RD---_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RB_1LE1RE_1LF0LG_1LD---_0LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2236_11 : ~halts (TM_from_str "1RB0LC_1LB1LA_0RD0RF_1LC1LE_1LF---_1RG0LD_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0LD0LF_1RC1RE_1RF---_1LG0RD_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2236_12 : ~halts (TM_from_str "1RB0LC_1LB1LA_0RD0RF_1LC1LE_1LF---_1RG0LD_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0LD0LF_1RC1RE_1RF---_1LG0RD_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2236_13 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD---_1RE0LE_0LA0RF_0RG0RD_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD---_1LE0RE_0RA0LF_0LG0LD_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2236_14 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD---_1RE0LE_0LA0RF_1RG0RD_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD---_1LE0RE_0RA0LF_1LG0LD_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
