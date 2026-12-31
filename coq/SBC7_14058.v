(* SBC7_14058.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14058) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14058_00 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1LF_1LA1LA_1RF0RC_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14058_01 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1LF_1RC1LA_1RF0RC_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14058_02 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1RF_1RF1LE_1LG0RC_0RE1LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0RD1LF_1LF1RE_1RG0LC_0LE1RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14058_03 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LA_1LE0RG_0LF0LF_1RB1LD_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0RA_1RE0LG_0RF0RF_1LB1RD_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14058_04 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_0RE0RA_1LF0LD_1LG0LA_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14058_05 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LA_1LB1RE_0RG1LF_0LE1RA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14058_06 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LA_1LB1RE_0RG1LF_1RC1RA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=100111 d1=110111 d1a=11 *)
Lemma sbc7_14058_07 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LC_1LE0RG_1LF1LG_0LA1LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1RC_1RE0LG_1RF1RG_0RA1RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G D E [0] [1] [0;1] [1] [1;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14058_08 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14058_09 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RA_1LE0RF_1RA1RF_0RG0LF_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14058_10 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RB_0RE0RA_1LF0LD_0LG0LA_1RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14058_11 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RB_0RE0RA_1LF0LD_1LG0LA_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100111 d1=100110 d1a=1 *)
Lemma sbc7_14058_12 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RB_0RE0RA_1LF0LD_1LG0LA_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [1] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14058_13 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RB_0RE0RA_1LF0LD_1LG0LA_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14058_14 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RB_0RE0RA_1LF0LD_1LG0LA_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
