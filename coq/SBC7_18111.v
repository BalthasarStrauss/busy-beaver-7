(* SBC7_18111.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18111) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18111_00 : ~halts (TM_from_str "1RB---_0RC1LC_0RD0RB_0LE1RA_1LD0LF_1RB0LG_0LF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18111_01 : ~halts (TM_from_str "1RB---_0RC1LC_0RD0RB_0LE1RF_1LD0LF_1RB0LG_0LF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18111_02 : ~halts (TM_from_str "1RB---_0RC1LC_0RD0RB_0LE1RF_1LD0LF_1RB0LG_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18111_03 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0RG_1RE0LE_0LF0LC_0LA1LD_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18111_04 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RF_1RB0LE_0RG0LF_1RE0LB_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18111_05 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RG_0LE0RD_1RA0LF_0LB0LB_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18111_06 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RF_0LE0RB_0RG0LF_1RE1LD_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18111_07 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RF_0LE0RA_1RB0LF_1RE0LB_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_18111_08 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1RC_1LE0RB_0RC0LF_1LG0LA_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_18111_09 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RG_1RE1RA_0LF0LG_1LA1LG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18111_10 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RF_1RB0LE_0LD1RC_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18111_11 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RG_0LD0LE_0LF1LE_1RA1RC_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18111_12 : ~halts (TM_from_str "1RB---_0RC1RE_1LC0LD_1LE0RG_1RF0LC_1RD0RA_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_18111_13 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RB_1RE1RA_0LF0LG_1LA1LG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18111_14 : ~halts (TM_from_str "1RB---_1LB0LC_0RD1RF_0LE0RA_1LF0RC_1RD1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
