(* SBC7_18490.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18490) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18490_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA---_1LA0LE_0RF1RC_1RG0RF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18490_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA---_1LA0LE_0RF1RD_1RG0RF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18490_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA---_1LA0LE_0RF1RD_1RG0RF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18490_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RB1LE_0RE0LC_0LF1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18490_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RB1LE_0RE0LC_0LG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18490_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RB1LE_0RE0LC_0RG---_0LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18490_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RB1LE_0RE0LC_1LG---_0RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18490_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RB1LE_0RE0LC_1RG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18490_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RB1LE_0RE0LC_1RG---_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18490_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RB1LE_0RF1LG_1RC0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18490_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RB1LE_0RF1LG_1RC0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18490_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RB1LE_1RF1LE_1RC0LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18490_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RF1LE_0RE0LC_1RC0LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18490_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RF1LE_0RE0LC_1RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18490_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RG1LE_0RE0LC_1LB---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
