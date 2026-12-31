(* SBC7_12914.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12914) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12914_00 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LF0RE_1RD1LC_0LA1LB_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LD0RB_1RF0LE_1LD1RC_0RA1RB_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12914_01 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LC_0LE0RG_1LA1LF_1LD0LA_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LD0RC_0RE0LG_1RA1RF_1RD0RA_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12914_02 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE0RC_1LF1RG_0RF1LD_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_12914_03 : ~halts (TM_from_str "1RB---_1LC1RA_1LE0LD_1LC0RE_1RF1RG_0RD1RE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_12914_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0RD_1LA1LE_0RF1RG_0RB1RE_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [0;0;1] [1] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12914_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LD_1LE1RF_1RD0LG_0RB1LE_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RD_1RE1LF_1LD0RG_0LB1RE_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12914_06 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_0LB0RB_1RD0RF_0RE1RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12914_07 : ~halts (TM_from_str "1RB---_1LC1RC_0RF0LD_0LE1RD_0RB1LG_1RB1RA_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12914_08 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1RD_1RF1LF_1RG0LD_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_12914_09 : ~halts (TM_from_str "1RB---_1LC1RC_1RF0LD_0LE0LG_1LB0RC_0RG0RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [0] [1] [0;1;0] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12914_10 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0RD_0RF0LE_0RB0LA_0LG1RF_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12914_11 : ~halts (TM_from_str "1RB---_1LC1RD_0LD1LA_0RF0LE_0RB1RC_1LG0RE_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12914_12 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_0RG1RC_1RF0LF_0RB1RC_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12914_13 : ~halts (TM_from_str "1RB---_1LC1RD_0LF1RD_0RE0LD_1LF0RA_0RG0LB_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12914_14 : ~halts (TM_from_str "1RB---_1LC1RD_1LD0LD_0RE1RE_0LF0RG_1RG0LG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G D [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
