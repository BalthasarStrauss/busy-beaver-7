(* SBC7_18181.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18181) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18181_00 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1RE1RA_0LC1RB_1LC1RF_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18181_01 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1LE_0LC0RA_1LF1RD_1RB0LE_1RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18181_02 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0RF_1RC0LE_1LD0LC_1RG0LC_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18181_03 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RE_0LE0LE_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18181_04 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RE_0LF0LE_0RG1RD_1LA0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18181_05 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RE_0LG0LE_0RF0LB_0LA0RB_1LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18181_06 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RF_0LE0RB_1RB0LB_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18181_07 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RE_0LE1RG_0RF0LB_0LA0LG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18181_08 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RE_0LE1RG_1RF0LB_0LD0RD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18181_09 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RE_0LE1RG_1RF0LB_0LD1RB_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18181_10 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RE_0LE1RG_1RF0LB_0LD1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18181_11 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RE_0LE1RG_1RF0LB_0LF1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18181_12 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RE_0LE1RG_1RF0LB_0LF1RB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18181_13 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RE_0LE1RG_1RF0LB_0LF1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18181_14 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RF_0LE---_0RG0LF_1RE0LB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
