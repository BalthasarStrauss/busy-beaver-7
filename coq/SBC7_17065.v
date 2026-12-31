(* SBC7_17065.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17065) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17065_00 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RC_1RA0LC_1RF1RF_0RD0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17065_01 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RD_1RF0LE_1RG1LC_0RA0RA_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17065_02 : ~halts (TM_from_str "1RB1RE_1LC---_1LE0RD_0RE0LC_1LF1RG_1RA0RD_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E G D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17065_03 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1RD_0RE0LA_0LF0RG_1RG0LG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17065_04 : ~halts (TM_from_str "1RB1RE_1LC---_1LF1RD_0RF0RE_1RC0RG_1RA0LG_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17065_05 : ~halts (TM_from_str "1RB1RE_1LC---_1LF1RD_1LF0RE_1RC1RG_1RA0LC_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17065_06 : ~halts (TM_from_str "1RB1RE_1LC---_1LF1RD_1LF0RE_1RD1RG_1RA0LC_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17065_07 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1LF_1RF1RE_0RC1RG_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17065_08 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1LF_1RF1RE_0RC1RG_1LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17065_09 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RB_1LA1RF_0RC0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17065_10 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RB_1LA1RF_0RC0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17065_11 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RB_1LA1RF_0RC0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17065_12 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RB_1RF0RG_0RC0RE_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17065_13 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RB_1RF0RG_0RC0RE_0LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17065_14 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RB_1RF0RG_0RC0RE_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
