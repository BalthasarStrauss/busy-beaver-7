(* SBC7_18726.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18726) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18726_00 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LE0RD_0RC1LC_1RF0LG_0RB---_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18726_01 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LA0RD_0RA1LE_1RF---_0LC0RB_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18726_02 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LA1RD_0RG1RE_1LA0RA_1LA0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18726_03 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD0LB_0LB1RE_1RF1RA_0RC0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18726_04 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD0LB_1LC1RE_1RF1RA_0RC0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_18726_05 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0LD_1LE0RA_0LA1RG_0LC0LD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_18726_06 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0LD_1LE0RA_0LA1RG_1LE0LD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_18726_07 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_0LE1RA_0RF1LG_1LG0LE_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_18726_08 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RA_0LA0LG_0RG0LD_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_18726_09 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RA_0LA0RC_0RG0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_18726_10 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RA_0LA0RC_0RG0LD_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_18726_11 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RA_0LA0RC_1RG0LD_0LG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_18726_12 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RA_0LA0RG_0RG0LD_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_18726_13 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RG_0LA0RC_1LE0LF_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_18726_14 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE1RA_0LA0RE_1LE0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
