(* SBC7_15132.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15132) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15132_00 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE1RB_1RC1LF_0LD1LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15132_01 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE1RB_1RC1LF_1RE0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15132_02 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE1RB_1RF1LF_1RE0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15132_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE1RF_1RA1RC_1LC---_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15132_04 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1RE0LG_0LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_15132_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1RE0RA_0LF---_1LC1LF_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0RD_1LE0LA_0RF---_1RC1RF_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15132_06 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1RE1LA_0LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15132_07 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1RE1LD_0LD1RF_1RB1LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15132_08 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LE_0LC---_1LF1LE_0LG0RE_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15132_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LE_0LC---_1LF1RE_1RA0LE_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15132_10 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LE_0LC0LF_1LC1RE_1RA1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15132_11 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LE_0LC0RF_1LC1RE_0LG---_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15132_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LE_0LC0RF_1LC1RE_1LG---_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15132_13 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LE_0LC1LE_1LC1RF_1LC1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15132_14 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LE_0LC1LE_1LF---_0LG0RD_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
