(* SBC7_18186.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18186) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18186_00 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_0LA0RE_1RF0LD_0RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18186_01 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_0LA0RE_1RF0LD_0RD1RG_0LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18186_02 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_0LA0RE_1RF0LD_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18186_03 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_0LA0RE_1RF0LG_0RD0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18186_04 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_0LA0RE_1RF0LG_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18186_05 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_0LA0RE_1RF1LG_0RD0RF_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18186_06 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD0RF_1LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18186_07 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD0RF_1LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18186_08 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD1LE_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18186_09 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LD_1LB0RE_0RF1LE_0RC0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18186_10 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18186_11 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18186_12 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0RA1LE_1LB0RF_0RG0RG_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18186_13 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0RA1LE_1LB0RF_1LG0RG_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18186_14 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0RE1RF_0LB0RA_1RG0RD_0LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
