(* SBC7_18483.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18483) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18483_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE1RD_1LA0LE_1RG0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18483_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE1RD_1LA0LE_1RG0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_18483_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE1RD_1LG0LC_1RG0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110011 d1=110111 d1a=101 *)
Lemma sbc7_18483_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RF_0LF0LE_1RE1LA_1RG0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [1] [0;0;1] [1] [1;1;0;0;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18483_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RG_0LE0RC_1RF0LB_0RB0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_18483_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0LG_1LE0RB_1LF0LA_0LC1RD_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18483_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB0LE_0LF0RF_1LG1RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18483_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB0LE_0RF1LE_0LC0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18483_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB0LE_0RF1LE_0LC1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18483_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF0LE_1RG0LC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18483_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF0LE_1RG0LC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18483_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF0LG_0LC0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18483_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF0LG_1LC0LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18483_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF0LG_1LE0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18483_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF0LG_1LG0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
