(* SBC7_15651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_15651_00 : ~halts (TM_from_str "1RB1LC_1RC---_0RD0RG_1LE1RA_0LF1LC_0LA1RF_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_15651_01 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LA_1RE1RD_0LC1LF_0RG1RF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_15651_02 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LA_1RE1RD_0LC1RF_0RG0LG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15651_03 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LG_0LB0RE_0RF1RE_1LF1LC_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0RG_0RB0LE_0LF1LE_1RF1RC_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15651_04 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RA_1LF0RE_0LA0RD_0LE1RG_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LA_1RF0LE_0RA0LD_0RE1LG_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_15651_05 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RC_0RG1RE_1LF0LE_0LA1LD_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15651_06 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_0LA0LE_0RA1LF_1LG0RD_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LF_0RA0RE_0LA1RF_1RG0LD_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_15651_07 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_0LA1LE_1RA1RA_1RA1RG_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_15651_08 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_0LA1LE_1RD1RA_1RA1RG_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15651_09 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_1RG1LE_1RA1RC_0RG0LC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15651_10 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_1RG1LE_1RA1RC_0RG0LC_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15651_11 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_1RG1LE_1RA1RC_0RG0LF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=- *)
Lemma sbc7_15651_12 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_0LA0RE_0RC0LF_1LE1RD_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15651_13 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LC_1RE0RG_0LA1LF_1RG1LF_0LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15651_14 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
