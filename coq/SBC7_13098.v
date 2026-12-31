(* SBC7_13098.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13098) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13098_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_0LC0LC_0RG0RD_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13098_01 : ~halts (TM_from_str "1RB---_1RC0RD_0LB1RF_1LE0RF_0LF0RC_0RG1LG_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G F [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_13098_02 : ~halts (TM_from_str "1RB---_1RC0RD_1LB1RA_1RF1LE_1LF1RF_0LC0RG_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [1] [1;0] [1] [1;0;0;1;0;1] [1;1;0;1;0;1] [1;0;1;0;1;0] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13098_03 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RA_0LE1LE_1RB1LF_0LC0LG_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LA_0RE1RE_1LB1RF_0RC0RG_1RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13098_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0LF0LE_1RG0LF_0RB0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13098_05 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0LF1LE_0RE0LC_0RB0LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13098_06 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0LF1RE_1RA1LF_0RB0LG_0LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13098_07 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_1RC1RE_1RA1LF_0RB0LG_0LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13098_08 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG0LE_1LD0RF_0LD---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13098_09 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG0LE_1LD1RF_1LD0RA_0RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13098_10 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG1LE_0RF0LE_1LE0LC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13098_11 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG1LE_0RF1LE_---0LC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13098_12 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_1RC0LE_1LF1RC_0LG1RD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13098_13 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0LD_0RE0LF_1LF1RG_0LC0RC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13098_14 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RC_1LD1LE_0LG0LF_1LE1LB_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LC_1RD1RE_0RG0RF_1RE1RB_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
