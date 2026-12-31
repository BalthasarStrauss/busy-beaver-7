(* SBC7_18371.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18371) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18371_00 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RA_0LE0RD_0RA1LE_1RG---_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18371_01 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RA_0LE0RG_0RA1LE_1RG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18371_02 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RA_0LE0RG_0RA1LE_1RG---_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18371_03 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RA_0LE0RG_0RA1LE_1RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18371_04 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RG_0LE0RC_0RA1LE_1RC---_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18371_05 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD0LD_0LE0RF_1LA1RE_0RG0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18371_06 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD0LD_0LE0RF_1LA1RE_0RG1LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C G [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18371_07 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD0RA_1RE---_1LF0LC_1RC0LE_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18371_08 : ~halts (TM_from_str "1RB0LC_0RC1RG_0RD1LE_1LB1RA_0LF---_0LA0LB_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18371_09 : ~halts (TM_from_str "1RB0LC_0RC1RG_0RD1LE_1LE1RA_0LF---_0LA0LB_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18371_10 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RA_0LE0RC_0RA1LF_0RA0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18371_11 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RA_0LE0RC_0RF1LE_1RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=100111 d1=110111 d1a=11 *)
Lemma sbc7_18371_12 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RA_0LE1RB_1RA1LF_0RA0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F G A [1] [1] [0;1] [1] [1;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18371_13 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RE_0LE1RF_1RB1LF_0LE0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18371_14 : ~halts (TM_from_str "1RB0LC_1LA---_0LD1LC_1RE1LC_1RF0RF_1RA1RG_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
