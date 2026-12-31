(* SBC7_18185.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18185) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18185_00 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18185_01 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LA_1RE0LE_1LG0RF_1LG0RB_0LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18185_02 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0LE_1RE0LC_0LA0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18185_03 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0RE_1LA0LE_1RF1LG_1RC0RF_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18185_04 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0RE_1LA0LE_1RF1LG_1RC0RF_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18185_05 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0RE_1LA0LE_1RF1LG_1RC0RF_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18185_06 : ~halts (TM_from_str "1RB---_1LC---_1RE0LD_1LC0LE_0LA0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18185_07 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LB_1LC1RE_1LF1RA_1RD0RG_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18185_08 : ~halts (TM_from_str "1RB---_1LC0LC_1LF0RD_1RG1LE_0RB0LA_1LA0LD_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18185_09 : ~halts (TM_from_str "1RB---_1LC0LC_1LF0RD_1RG1LE_0RB0LA_1RG0LD_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18185_10 : ~halts (TM_from_str "1RB---_1LC0LC_1LF0RD_1RG1LE_0RB0LC_1LA0LD_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18185_11 : ~halts (TM_from_str "1RB---_1LC0LC_1LF0RD_1RG1LE_0RB1LE_1LA0LD_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18185_12 : ~halts (TM_from_str "1RB---_1LC0LC_1LF0RD_1RG1LE_0RE0LC_1LA0LD_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18185_13 : ~halts (TM_from_str "1RB---_1LC0LD_0RB0LC_1LE0RF_1LA0LF_1RG1LC_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18185_14 : ~halts (TM_from_str "1RB---_1LC0LD_0RC0LD_1LE0RF_1LA0LF_1RG1LC_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
