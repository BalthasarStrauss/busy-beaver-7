(* SBC7_18967.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18967) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18967_00 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LD_0LE0RF_1LC0LE_0RA---_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_18967_01 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LD_0LE0RF_1LC0LE_0RA---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18967_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1LB1RB_0LD1RF_---1RA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18967_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1LB1RB_0LF1RF_---1RA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18967_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1LB1RB_0RD1RF_---1RA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18967_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1LB1RB_1LC1RF_---1RA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18967_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1LB1RB_1LF1RF_---1RA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18967_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1LB1RB_1RB1RF_---1RA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18967_08 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1LB1RB_1RB1RF_---1RE_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18967_09 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1LE1RB_1LC1RF_---1RA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18967_10 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RF0LD_1LE1RB_1LC---_1RB1RF_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18967_11 : ~halts (TM_from_str "1RB0RD_1LC1LB_1LD0RB_0LE0LF_1RF1LG_0RG---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RB_1RD0LB_0RE0RF_1LF1RG_0LG---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18967_12 : ~halts (TM_from_str "1RB0RD_1LC1LC_0LF0RA_0RE1RG_1LC1RF_1RD0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18967_13 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RD0LC_0RE0RA_0LB1RF_0RG---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18967_14 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RD0LC_0RE0RA_0LB1RF_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.
