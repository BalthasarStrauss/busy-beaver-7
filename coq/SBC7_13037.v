(* SBC7_13037.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13037) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13037_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LF0LD_1RE0LE_0RB0LA_0RG1RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_13037_01 : ~halts (TM_from_str "1RB---_1LC1RF_0RA0LD_0LE1RB_0LF0RF_1RG0LC_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C F [0] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13037_02 : ~halts (TM_from_str "1RB---_1LC1RF_0RA0LD_1LE1LA_0RD0LG_0LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LA0RD_1RE1RA_0LD0RG_0RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13037_03 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LD_1LE0RG_1LA1RG_0RC0RA_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13037_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_0LE0LC_1LB0LC_1RE1LG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LB0RD_0RE0RC_1RB0RC_1LE1RG_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13037_05 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LB_0RA1RE_1RB1RG_1LC0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13037_06 : ~halts (TM_from_str "1RB---_1LC1RF_1RE1LD_0RE0LD_1RD0LB_0RG1LD_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13037_07 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0RC_1RE1LF_0RB0LC_0LE0LA_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RD0LC_1LE1RF_0LB0RC_0RE0RA_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13037_08 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LC_1RF0LF_0RB0LF_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13037_09 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LD_1RF0LF_0RB0LF_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13037_10 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LD_1RF1RE_0RB1LD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13037_11 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB1RE_1RF0LF_0RB0LF_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13037_12 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RC1LE_1RF0LG_0RB0LF_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13037_13 : ~halts (TM_from_str "1RB---_1LC1RG_0RG0LD_0LE0RC_1RF0LF_0RA0LF_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G A [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13037_14 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_1LE1LC_0RF1RC_1RB1RA_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
