(* SBC7_16614.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16614) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16614_00 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1RD_0LE---_1RA0LF_1LG1LE_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_16614_01 : ~halts (TM_from_str "1RB1RB_0LB0RC_0RD---_1RE0LC_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16614_02 : ~halts (TM_from_str "1RB1RB_0LC---_0LE0LD_1RE1LC_0RF1RG_1LD0LD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16614_03 : ~halts (TM_from_str "1RB1RB_0LC---_0LE0LD_1RE1LC_0RF1RG_1LD1RB_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16614_04 : ~halts (TM_from_str "1RB1RB_0LC---_0LF0LD_0RE1LC_1RA1RF_1RG1LC_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16614_05 : ~halts (TM_from_str "1RB1RB_0LC---_0LF0LD_0RE1RC_1RA1RF_1RG1LC_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16614_06 : ~halts (TM_from_str "1RB1RB_0LC---_0LF0RD_0RE1LG_1LC1RF_1RD0LD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16614_07 : ~halts (TM_from_str "1RB1RB_0LC---_0RD0RB_0RE1LF_1LC1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16614_08 : ~halts (TM_from_str "1RB1RB_0LC---_0RD0RB_0RE1LF_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16614_09 : ~halts (TM_from_str "1RB1RB_0LC---_0RD0RC_1LE1RF_0LF0RA_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16614_10 : ~halts (TM_from_str "1RB1RB_0LC---_0RD0RD_0RE1LF_1LC1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16614_11 : ~halts (TM_from_str "1RB1RB_0LC---_0RE0LD_1RC1LG_0RF0RC_1RA1RD_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16614_12 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0LD_1RE1LG_0RC1RF_1RA0RE_0LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16614_13 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0RD_0RE0LD_1LB1RF_1RG0LD_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16614_14 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0RD_0RE0LD_1LB1RF_1RG1LG_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
