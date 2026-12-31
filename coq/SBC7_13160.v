(* SBC7_13160.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13160) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13160_00 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_1LE0RF_1RF1RC_0LB1RG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=101 d1a=- *)
Lemma sbc7_13160_01 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1LD_1LE0RF_1RF0LG_0RA0RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C B [0] [1] [1] [1] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13160_02 : ~halts (TM_from_str "1RB---_1LC1RD_1LA0LB_0LG1RE_1RF0LF_1LC0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13160_03 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0RD_1RG0LC_0RF0LG_0LD0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13160_04 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1LE1RG_1LF0LF_0LC0RD_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LA0RD_1RE1LG_1RF0RF_0RC0LD_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C E [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13160_05 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LB_1RB0RE_0RF0RA_0RG0LB_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13160_06 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1LA1LE_0RF0LB_0LG1LF_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1RA1RE_0LF0RB_0RG1RF_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13160_07 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_0LG1RA_1LC0RF_1RB1RG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13160_08 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_1RA0LE_0LG0RF_0LD0RF_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RB_1LA0RE_0RG0LF_0RD0LF_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13160_09 : ~halts (TM_from_str "1RB---_1LC1RE_1RF0LD_1LE1RD_0RF0RG_1RB1RA_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_13160_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LB_0LE0RG_1LA0LC_0RA1LG_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RB_0RE0LG_1RA0RC_0LA1RG_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [1] [0;1;1] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [0;1;1;0;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13160_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1RD_1RE0LE_0RB1RC_0RG1RA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13160_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD1LC_0LG1RA_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13160_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB1LC_1RD1RG_0RC1RA_0LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13160_14 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RG0LB_0LF0RC_1RD1RA_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.
