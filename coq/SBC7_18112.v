(* SBC7_18112.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18112) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18112_00 : ~halts (TM_from_str "1RB---_1LB0RC_0RD1LD_0LE0RA_1LF1RF_1RD1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18112_01 : ~halts (TM_from_str "1RB---_1LB0RC_0RF1LD_0LE0RB_1RC0LC_1RG1RE_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18112_02 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LC_1LE0RF_1RG0LF_0RG0RA_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18112_03 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_1LC1RE_0RF1RA_1RG1LF_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18112_04 : ~halts (TM_from_str "1RB---_1LC0LE_1LA0LD_1LB1RG_0LC0RF_1RD1RF_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F B [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_18112_05 : ~halts (TM_from_str "1RB---_1LC0LE_1LG0RD_0RA1RE_0RF1RD_0LC0LG_0LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [0;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18112_06 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RE1LG_0LB1RA_0RD0RF_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18112_07 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RE1LG_0LB1RA_0RD0RF_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18112_08 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RE1LG_0LB1RA_0RG0RF_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18112_09 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LB0RF_1RD1RB_0LA0RG_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18112_10 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1LA0RE_1RF1RA_0RD1RF_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18112_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LC_0LE1RA_1LC1RF_0RD1LC_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18112_12 : ~halts (TM_from_str "1RB---_1LC0RC_0RF1LD_0LE0RB_1RC0LC_1RG1RE_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18112_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RF1LD_0LE0RB_1RC0LC_1RG1RE_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18112_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_0LG1LF_1LC1RG_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
