(* SBC7_16833.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16833) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16833_00 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RG_0RE0LB_1LF1RE_1RC0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16833_01 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD---_0LE0RE_1RA0LF_1LG0RB_1LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16833_02 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0LE_0RE0LB_1LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16833_03 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0LE_1RE0LB_1LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16833_04 : ~halts (TM_from_str "1RB1RD_0RC0RB_0LD0RA_1RE---_1LF0LB_1RC0LG_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16833_05 : ~halts (TM_from_str "1RB1RD_0RC0RB_0LD0RA_1RE---_1LF0LG_1RC0LE_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16833_06 : ~halts (TM_from_str "1RB1RD_0RC0RB_0LD0RA_1RE---_1LF0LG_1RC0LE_0LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16833_07 : ~halts (TM_from_str "1RB1RD_0RC0RB_0LD0RA_1RE0RG_1LF0LC_1RC0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16833_08 : ~halts (TM_from_str "1RB1RD_0RC0RB_0LD0RE_1RE1LG_1RF---_1LA0RA_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F B [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16833_09 : ~halts (TM_from_str "1RB1RD_0RC0RB_0LD0RE_1RE1LG_1RF---_1LG0RA_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16833_10 : ~halts (TM_from_str "1RB1RD_0RC0RB_0RD0RG_1LE1RF_1LF0RF_0LA0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16833_11 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0LG_1RG1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16833_12 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0RG_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16833_13 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC1RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_16833_14 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_1LD0RF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0;0] 15000%N. Qed.
