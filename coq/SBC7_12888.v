(* SBC7_12888.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12888) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12888_00 : ~halts (TM_from_str "1RB---_0LC1RF_0LF1LD_0LE0RB_1LB---_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12888_01 : ~halts (TM_from_str "1RB---_0LC1RF_0LF1LD_0LE1RE_1LB1LG_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_12888_02 : ~halts (TM_from_str "1RB---_0LC1RF_0RA0LD_1LE0RC_1RF0LB_0RG0RF_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D B [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_12888_03 : ~halts (TM_from_str "1RB---_0LC1RF_0RD1LD_1RE0LF_1LC0RB_1LG0RD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_0LD1RD_1LE0RF_1RC0LB_1RG0LD_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B F [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_12888_04 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0LE_1LB0LF_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_12888_05 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0LE_1LB0RA_0RG0RE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12888_06 : ~halts (TM_from_str "1RB---_0LC1RF_1RD0LB_1RE0RE_1RF1RA_1LC0RG_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12888_07 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LD_0LE1LF_1LB0RA_0RG0RE_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12888_08 : ~halts (TM_from_str "1RB---_0LC1RF_1RE1LD_0LE0LC_1LC0RA_1RG0RC_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1LE1RD_0RE0RC_1RC0LA_1LG0LC_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12888_09 : ~halts (TM_from_str "1RB---_0LC1RG_0LE0RD_1LB0LG_1RF0RD_1RA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12888_10 : ~halts (TM_from_str "1RB---_0LC1RG_1LB0LD_1RE0LA_0RF1LF_0RB0RE_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12888_11 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1RD_0RC0LG_0LF1LD_1RB1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RE1LD_0LC0RG_0RF1RD_1LB1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=101 *)
Lemma sbc7_12888_12 : ~halts (TM_from_str "1RB---_0LC1RG_1LF0LD_0RE0LE_1LB0RF_1RG1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12888_13 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE0LE_0RG1LF_0LE1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12888_14 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE1RF_0RG0RF_0LC0LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
