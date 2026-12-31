(* SBC7_18177.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18177) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18177_00 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RB0LF_1LD0LC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B E [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18177_01 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RB0LF_1LD0LC_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B E [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18177_02 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RB0LF_1LD0LF_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18177_03 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RB0LF_1LD0LF_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18177_04 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RB0LF_1LD0LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18177_05 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RB0LF_1LD0LF_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B E [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18177_06 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RB0LF_1LD0LF_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B E [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18177_07 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RG_0LE0RB_1RB0LF_1LD0LF_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B E [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_18177_08 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE0RD_1RA0LF_1LD0LG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18177_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE1RB_1RG0LF_0RC1LD_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18177_10 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE1RB_1RG0LF_0RC1LD_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18177_11 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE1RB_1RG0LF_0RC1LD_0LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18177_12 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE1RB_1RG0LF_0RC1LD_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18177_13 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE1RB_1RG0LF_0RC1LD_0LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_18177_14 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RG_0RE1LF_1LF0LD_0LG0RF_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
