(* SBC7_18188.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18188) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18188_00 : ~halts (TM_from_str "1RB---_1LC0LF_---0LD_1RE0LE_1RB1LF_0LD0RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_18188_01 : ~halts (TM_from_str "1RB---_1LC0LF_0LD0LB_1RE1LC_0RF0RE_0LA0RG_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_18188_02 : ~halts (TM_from_str "1RB---_1LC0LF_0LE0LD_1LB0RG_0RA1LA_0RC1RG_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B C G [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18188_03 : ~halts (TM_from_str "1RB---_1LC0LF_1LA0LD_1RE1LG_1RF0RE_1LC0RD_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18188_04 : ~halts (TM_from_str "1RB---_1LC0LF_1LA0LD_1RE1LG_1RF0RE_1LC0RD_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18188_05 : ~halts (TM_from_str "1RB---_1LC0LF_1LA0LD_1RE1LG_1RF0RE_1LC0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18188_06 : ~halts (TM_from_str "1RB---_1LC0LF_1LA0LD_1RE1LG_1RF0RE_1LC0RD_0RG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_18188_07 : ~halts (TM_from_str "1RB---_1LC0LF_1LD1RD_1RF0LE_0RG0RF_1LB0RD_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F E [0] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18188_08 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RE0RD_0RF0RE_0LA0RG_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18188_09 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RE0RD_1RG1RF_0RD0LG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18188_10 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RE0RD_1RG1RF_0RD0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18188_11 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RE0RD_1RG1RF_0RD1RA_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18188_12 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RE0RD_1RG1RF_0RD1RB_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18188_13 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LD_1RE0LG_1RB0RA_0LD0RC_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18188_14 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1RE0LE_1RB1LF_0LD0RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
