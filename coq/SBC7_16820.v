(* SBC7_16820.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16820) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16820_00 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RE_0RE0LE_0RG0LF_1RC1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16820_01 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RF_0LE1LB_1RB1LD_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16820_02 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_0LE0RB_0RF1LF_0LA1RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16820_03 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_0LE0RB_0RF1LF_0LA1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16820_04 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_0LE0RB_1RB0LF_0RC0LF_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16820_05 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_0LE0RB_1RB0LF_0RC1RD_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16820_06 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_0LE0RB_1RB1LF_0LA1LB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16820_07 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_0LE0RB_1RB1LF_0LE1LB_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16820_08 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_0LE0RB_1RF0LF_0RC0LB_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16820_09 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_0LE0RB_1RF0LF_0RC0LF_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16820_10 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_0LE1RG_0RF1LD_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16820_11 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_1LE0RB_0RG1RF_0RC0LF_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16820_12 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_1LE1LB_0LA0RF_0RD0LD_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_16820_13 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LF_1RE0RA_0LF0LF_1RA1LG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01010 d1=11010 d1a=1 *)
Lemma sbc7_16820_14 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LG_1LE0RF_0LA0LE_1RG0LD_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;1;0] [0] [0;1;0;1;0] [1;1;0;1;0] [0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.
