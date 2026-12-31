(* SBC7_12948.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12948) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_12948_00 : ~halts (TM_from_str "1RB---_0LC1RD_1RA1LB_0RE1LD_0RF0RG_0LG1RF_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C E B [0] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12948_01 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_0RC0LG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12948_02 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RD0LA_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=011010 d1a=- *)
Lemma sbc7_12948_03 : ~halts (TM_from_str "1RB---_0LC1RE_0RE0LD_1RA1LB_1RF1LD_0RG0RB_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C B [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_12948_04 : ~halts (TM_from_str "1RB---_0LC1RE_1RD0LB_1RA1RB_1LC1RF_0RC0RG_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_12948_05 : ~halts (TM_from_str "1RB---_0LC1RF_0LE0RD_1LB1RE_1RE1RB_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12948_06 : ~halts (TM_from_str "1RB---_0LC1RF_0LF1LD_0LE0RB_1LB0RA_0RG0RE_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12948_07 : ~halts (TM_from_str "1RB---_0LC1RF_0LG0LD_0LE1LD_1RA1RF_1RC0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12948_08 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0LD_1RA1LC_0RF1RG_1RG1RF_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12948_09 : ~halts (TM_from_str "1RB---_0LC1RF_1LF1LD_0LE0RB_1LB0RD_1RD0RG_1LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_12948_10 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0LE_1LB0RG_1RD0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_12948_11 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0RC_1LB0RA_0RG0RE_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_12948_12 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_1RC0LE_1LB0LF_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12948_13 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LD_0LE0RB_1LB0RA_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12948_14 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LD_0LE0RB_1LB0RA_0RG0RE_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
