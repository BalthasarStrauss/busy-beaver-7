(* SBC7_16786.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16786) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16786_00 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LE0LD_1LB0LC_1LF0RA_1LA---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RE0RD_1RB0RC_1RF0LA_1RA---_1LC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16786_01 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LE0LD_1LB0RB_0RF0RA_1RE---_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RE0RD_1RB0LB_0LF0LA_1LE---_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16786_02 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LE0LD_1LB1RF_1LF0RA_0RA---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RE0RD_1RB1LF_1RF0LA_0LA---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16786_03 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LE0LD_1LB1RF_1LF0RA_0RA---_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RE0RD_1RB1LF_1RF0LA_0LA---_0RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_16786_04 : ~halts (TM_from_str "1RB1RC_1LC1LG_0RA1RD_1LE0LD_0LF1LC_1RF0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16786_05 : ~halts (TM_from_str "1RB1RC_1LC1LG_1LD0RA_1LE1RD_0RA1LF_---0LB_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_1RD0LA_1RE1LD_0LA1RF_---0RB_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16786_06 : ~halts (TM_from_str "1RB1RC_1LC1RC_0LE0LD_1LA0RB_0LF0RA_0RA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LC_0RE0RD_1RA0LB_0RF0LA_0LA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16786_07 : ~halts (TM_from_str "1RB1RC_1LC1RC_0LE0LD_1LA0RB_0LF0RA_0RA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LC_0RE0RD_1RA0LB_0RF0LA_0LA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16786_08 : ~halts (TM_from_str "1RB1RC_1LC1RC_0LE0LD_1LA0RB_0LF0RA_1RC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LC_0RE0RD_1RA0LB_0RF0LA_1LC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16786_09 : ~halts (TM_from_str "1RB1RC_1LC1RC_0LE0LD_1LA0RB_0LF0RA_1RC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LC_0RE0RD_1RA0LB_0RF0LA_1LC1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16786_10 : ~halts (TM_from_str "1RB1RC_1LC1RC_0LE0LD_1LA0RB_0LF0RE_0RA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LC_0RE0RD_1RA0LB_0RF0LE_0LA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16786_11 : ~halts (TM_from_str "1RB1RC_1LC1RC_0LE0LD_1LA0RB_0LF0RE_0RA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LC_0RE0RD_1RA0LB_0RF0LE_0LA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16786_12 : ~halts (TM_from_str "1RB1RC_1LC1RC_0LG1LD_0RE0LG_0RA0LF_1LA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LC_0RG1RD_0LE0RG_0LA0RF_1RA---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16786_13 : ~halts (TM_from_str "1RB1RC_1LC1RC_0LG1LD_0RE0LG_1RC0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LC_0RG1RD_0LE0RG_1LC0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16786_14 : ~halts (TM_from_str "1RB1RC_1LC1RC_1RF1LD_0RA0LE_0LC1LA_1RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
