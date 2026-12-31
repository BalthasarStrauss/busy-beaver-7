(* SBC7_12679.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12679) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_12679_00 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RF_1LG1LE_0LD1LA_1RD0RE_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LF_1RG1RE_0RD1RA_1LD0LE_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12679_01 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RE_1LE1RF_0LF---_0RG0LC_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12679_02 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LE_0LF0LC_0RD1RG_0RB0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12679_03 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0LF0LE_1LD0LF_0RB0LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12679_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0LF1LE_0RG0LC_0RB0RA_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12679_05 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG0LE_1LD0RF_0LB---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12679_06 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0LD_0RE0LF_1LF1RA_0LC0LG_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12679_07 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0LD_0RE0LF_1LF1RG_0LC1LA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12679_08 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RG_0LF0RE_1LC1RC_1RA1RC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12679_09 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RG_1LE1RD_0LG0RF_0LB1LC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12679_10 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RG_0RE1LD_0LG0LF_1LE0LG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_12679_11 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LE_1LC0RA_1LF0RA_0LG1LG_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_12679_12 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LB_1LE0LD_1LF0LG_0RG1RE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RB_1RE0RD_1RF0RG_0LG1LE_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D G [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12679_13 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RA_0LE0LC_1LB0LC_0RG1LD_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12679_14 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RE_1RE0LF_1LD0RA_0RG1RC_0LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
