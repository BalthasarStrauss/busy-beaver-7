(* SBC7_18430.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18430) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18430_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RE1LE_0RA1RF_0LC0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18430_01 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1LD1LF_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18430_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1LD1LF_0RD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18430_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1LD1RF_0LA0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18430_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RF0LE_1LD1RF_0LD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18430_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RE_0LF0LE_1RB1LF_0RA1LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18430_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RE_1RB0LE_1RB1LF_0RA1LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18430_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LF_1RE0LD_1LE0RA_0RE1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18430_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RD_1RE0LC_0LB0RF_0LF1LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18430_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LD_1RE1LF_1LA0LF_0LC0RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18430_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD1LF_1RE0RG_1LA0RC_0RF0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18430_11 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LA0LD_0LB0RF_---1RD_1RG0LD_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18430_12 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LA0RD_0RB0RF_0RA1LB_1RD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18430_13 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD0RA_1RC0LE_1LD1RF_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18430_14 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD0RA_1RC0LE_1LD1RF_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
