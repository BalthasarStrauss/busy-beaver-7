(* SBC7_17985.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17985) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17985_00 : ~halts (TM_from_str "1RB---_0LC1LF_0RA0LD_1LE1RC_1RF0LB_0RG0RF_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=010011 d1a=- *)
Lemma sbc7_17985_01 : ~halts (TM_from_str "1RB---_0LC1LF_1LE0LD_1RA1LB_1RF0RE_0RG1RE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17985_02 : ~halts (TM_from_str "1RB---_0LC1LF_1LE0LD_1RA1LC_0RF0LF_1RG1RF_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17985_03 : ~halts (TM_from_str "1RB---_0LC1LG_0RA0LD_1LE1RC_1RF0LB_1RD1RG_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D B [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17985_04 : ~halts (TM_from_str "1RB---_0LC1RC_1LB0LD_1RE0LA_0RF0RF_0RG0RE_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_17985_05 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LD_0RE0LF_1RG1RA_0LC1LE_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_17985_06 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LD_0RE0LF_1RG1RA_0LC1LE_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17985_07 : ~halts (TM_from_str "1RB---_0LC1RD_1RA1RD_1RE0RG_0LE0LF_0LC1LF_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17985_08 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_0LB0LA_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17985_09 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_1RF0RG_0LF0LC_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_17985_10 : ~halts (TM_from_str "1RB---_0LC1RE_1LF1LD_1LA0RE_1RG1RC_1RF0LB_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D C [0] [0] [0;1;0;1] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17985_11 : ~halts (TM_from_str "1RB---_0LC1RE_1RD0LB_1RA1RB_1LC1RF_0RC0RG_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17985_12 : ~halts (TM_from_str "1RB---_0LC1RF_0LG0LD_0LE1LD_1RA1RF_1RC0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17985_13 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE0RB_0LF1RE_1RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17985_14 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0LD_1RA1LC_0RB0LF_1RG1RF_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
