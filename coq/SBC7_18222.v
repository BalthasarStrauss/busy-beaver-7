(* SBC7_18222.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18222) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18222_00 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18222_01 : ~halts (TM_from_str "1RB---_1RC0LE_0LD1RD_0RG1LB_0LF1LB_1RA1RF_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18222_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1LG_1RE0RD_1LF0RC_0LA0LC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18222_03 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1LG_1RE0RD_1LF0RC_1LA0LC_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18222_04 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1LG_1RE0RD_1LF0RC_1LA0LC_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18222_05 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RE_1LE0LG_0LB1RG_0RD1LE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18222_06 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RE_1LE1RB_0LB---_0LG0LC_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18222_07 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LG_1LE0LG_0LB0RC_0RD1LE_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18222_08 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RD_1LE0LG_0LB1LG_0RD1LE_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18222_09 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LE_1RE1RG_1LF0RC_0LB1LA_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18222_10 : ~halts (TM_from_str "1RB---_1RC0RA_0LD0RG_1LE1RD_0RD0LF_1RA0LC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18222_11 : ~halts (TM_from_str "1RB---_1RC0RA_0LD0RG_1LE1RD_0RD0LF_1RA0LC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18222_12 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RF_1LE0LD_0LF0LG_0RA0LF_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18222_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_0LF0LE_1RB0LF_1RE0LG_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E B [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18222_14 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1LE_1LE1RG_0LF0RB_0LA0LG_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.
