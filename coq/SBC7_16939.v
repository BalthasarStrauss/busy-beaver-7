(* SBC7_16939.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16939) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16939_00 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RA1LD_0LB1LC_0RG0RA_0RD---_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16939_01 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RA1LD_0LE0RB_1LA1LB_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16939_02 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RG1RD_1LA0RG_0RD1LB_1RG0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16939_03 : ~halts (TM_from_str "1RB1RE_0LC1RG_---1LD_1RE0LA_1LD1RF_1RG0RB_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=111010 d1=011010 d1a=01 *)
Lemma sbc7_16939_04 : ~halts (TM_from_str "1RB1RE_0LC1RG_0LD1LB_1RD0LE_0RA0RF_1LB---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16939_05 : ~halts (TM_from_str "1RB1RE_0LC1RG_1LD0RB_1RA1LF_0RF---_1LB0RC_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LG_1RD0LB_1LA1RF_0LF---_1RB0LC_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16939_06 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RA1LD_0LE0RB_0RF0LE_1LB---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16939_07 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RA1LD_0LE0RB_0RF0LE_1LB---_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16939_08 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RA1LD_0LE0RB_0RF0LG_1LB---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B G [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16939_09 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RD1LB_0RA0LD_0RF0LF_1RC0RD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16939_10 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RD1LB_0RA0RD_1RF0RD_1RC1LE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16939_11 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RD1LB_0RA1LF_0RF0RD_1RC0LE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16939_12 : ~halts (TM_from_str "1RB1RE_0RC---_0LD1LG_0LA1LD_0RF0RG_1LD0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16939_13 : ~halts (TM_from_str "1RB1RE_0RC---_0LD1LG_0LA1LD_0RF0RG_1RC0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16939_14 : ~halts (TM_from_str "1RB1RE_0RC---_0LD1LG_0LA1LD_1RF0RG_0LD0LD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
