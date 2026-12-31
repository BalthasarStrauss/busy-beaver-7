(* SBC7_18062.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18062) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18062_00 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1RD_0RE0RA_1LF0RC_0LG0LE_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18062_01 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RA_0RE0LE_1LF0LA_0LG0RG_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18062_02 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RD_0RE0LD_1RF1RA_0LF1LG_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18062_03 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RD_0RE0LD_1RF1RA_0LG0LD_0LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18062_04 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RD_0RG0LE_0LE1LF_0LC1RD_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18062_05 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RD_0RG0LE_1LF1RE_0LC0RD_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18062_06 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RD_0RG1LE_0LC1RF_1LF0LD_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18062_07 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1LF_0RE0LD_1RF1RA_0LC1RG_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010110 d1=011010 d1a=- *)
Lemma sbc7_18062_08 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_1RE0RA_1LF0LG_1RG0LE_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [0] [0] [0;0;1] [0] [0;1;0;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_18062_09 : ~halts (TM_from_str "1RB---_1RC1RF_0LC1RD_1LE0RB_0LG1RF_0RC0RD_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18062_10 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RF_1LB0RE_0RC0LC_1RD1LG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18062_11 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RA_0LE1LA_1LB0LF_0RG0RG_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18062_12 : ~halts (TM_from_str "1RB---_1RC1RF_1LC0LD_0LE1LD_1RA1RB_1RC0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18062_13 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_0LB0LE_1RA0LC_1LD0RE_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18062_14 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RB_1LD0LE_0LF1RD_1RA1LD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
