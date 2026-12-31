(* SBC7_16256.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16256) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16256_00 : ~halts (TM_from_str "1RB1LE_1LC---_0RE1RD_0RC0LA_1RF0LG_0RA0LG_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_16256_01 : ~halts (TM_from_str "1RB1LE_1LC---_0RF1RD_1RC0LA_0LD1LF_1RA1RG_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16256_02 : ~halts (TM_from_str "1RB1LE_1LC---_0RG1RD_0LA0RE_0LF0LB_1RC0LD_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_0LG1LD_0RA0LE_0RF0RB_1LC0RD_1RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16256_03 : ~halts (TM_from_str "1RB1LE_1LC---_1LD1LC_1LE0LG_0RF0LD_0RA0LG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RD1RC_1RE0RG_0LF0RD_0LA0RG_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16256_04 : ~halts (TM_from_str "1RB1LE_1LC---_1LG1RD_1LC0RE_0LF1RF_0RC0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1RG1LD_1RC0LE_0RF1LF_0LC0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16256_05 : ~halts (TM_from_str "1RB1LE_1LC---_1RA0LD_1LC1LF_1RF1RE_0RC1RG_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16256_06 : ~halts (TM_from_str "1RB1LE_1LC---_1RA0LD_1LC1LF_1RF1RE_0RC1RG_1LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16256_07 : ~halts (TM_from_str "1RB1LE_1LC---_1RA0RD_0RE0LE_1LF0RG_1RE0LA_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16256_08 : ~halts (TM_from_str "1RB1LE_1LC---_1RA1RD_0RE0LA_1RC0LF_1LG0RD_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_16256_09 : ~halts (TM_from_str "1RB1LE_1LC---_1RA1RD_1RF0LA_0LD1LG_1RG0RF_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_16256_10 : ~halts (TM_from_str "1RB1LE_1LC---_1RA1RD_1RF0LA_0LD1LG_1RG0RG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16256_11 : ~halts (TM_from_str "1RB1LE_1LC---_1RB0LD_1RE1LC_1LF1RG_1RE0RA_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16256_12 : ~halts (TM_from_str "1RB1LE_1LC---_1RC1RD_0RG0LE_0LC1LF_0LE0RE_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16256_13 : ~halts (TM_from_str "1RB1LE_1LC---_1RD0LB_0RA1LD_1RF1LG_0RC0RE_1RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_16256_14 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1LD_0LE0LF_0LC1LB_0RG0RA_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1LF1RD_0RE0RF_0RC1RB_0LG0LA_0LG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.
