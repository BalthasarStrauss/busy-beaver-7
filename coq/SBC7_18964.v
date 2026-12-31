(* SBC7_18964.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18964) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18964_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB1LC_1LA0LE_1RA1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18964_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB0LD_1LA0LB_1RA0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18964_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB0LD_1LA0LB_1RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18964_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LG_1RD1RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18964_04 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD1RA_1RC0LE_1LD1RC_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18964_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD1RA_1RC0LE_1LD1RC_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18964_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD1RA_1RC0LE_1LD1RE_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18964_07 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RA1LD_1LE0RB_0LC0LG_1LC1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LA1RD_1RE0LB_0RC0RG_1RC1RF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18964_08 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RA1RD_0RA1RE_0LF0LD_1LC1LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18964_09 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RB1LD_0LE0RC_1RA0LA_---1RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B A [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18964_10 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RB1LD_0LE0RC_1RA0LA_1RG1RE_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B A [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18964_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RD0LC_0LE0RA_---1LC_1RG0LB_1RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18964_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RD0LC_0LE0RA_---1LC_1RG0LC_1RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18964_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RD0LC_0LE0RA_1LA1LC_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18964_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RD0LC_0LE0RA_1LG1LC_1RA0LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
