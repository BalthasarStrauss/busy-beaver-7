(* SBC7_20242.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20242) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20242_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LF0LD_0RE0LE_1LC---_1RG0RC_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_20242_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LG1LD_1LE---_1RF0LC_0RA0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20242_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LB1RB_---1RF_1RB0RD_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20242_03 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LC0LB_0LF---_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20242_04 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LC0LB_0LF---_0LC0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20242_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LC0LB_0LF---_0LC0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20242_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LC0LD_0LF---_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20242_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LC0LD_0LF---_0LC0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20242_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LC0LD_0LF---_0LC0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20242_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RD0LB_1RF0RE_0LC1RF_0RA0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20242_10 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RE0LD_1LC1RB_1LB0RF_1RA0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20242_11 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RE0LD_1LC1RD_1LB0RF_1RA0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20242_12 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RG0LD_1RE0LF_1RC---_0LD1LG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LG0RD_1LE0RF_1LC---_0RD1RG_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20242_13 : ~halts (TM_from_str "1RB1RE_1LC1LA_0LG0LD_1LA---_1RF0RE_1LG1LB_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_0RG0RD_1RA---_1LF0LE_1RG1RB_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20242_14 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LC_1LE0LA_1LF0RA_1LG0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD0RC_1RE0RA_1RF0LA_1RG0LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
