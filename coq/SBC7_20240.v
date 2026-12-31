(* SBC7_20240.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20240) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20240_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG0LD_1RE0LF_1RC---_0LD1LG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LG0RD_1LE0RF_1LC---_0RD1RG_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_20240_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LD0LD_1LE0LF_1RA---_0LB0RF_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_20240_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LD0LD_1LE0LF_1RA---_0LB1LC_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [0;0;1] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_20240_03 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LE0LD_1LE---_1RF1LB_0RA0LE_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RE0RD_1RE---_1LF1RB_0LA0RE_0RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20240_04 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_0LE---_1LC---_1RF0RB_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20240_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_0LE0LB_1LC---_1RF0RB_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20240_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_0LE0LE_1LC---_1RF0RB_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20240_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_0RE0LB_1LC---_1RA0RB_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20240_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_0RE0LB_1LC---_1RA0RE_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20240_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_0RE0LE_1LC---_1RA0RB_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20240_10 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF0LD_0RE0LE_1LC---_1RA0RE_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20240_11 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF1RD_1LA0LC_0LD0RB_---1LE_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RF1LD_1RA0RC_0RD0LB_---1RE_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20240_12 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF1RD_1LA0LC_0LD0RB_---1LE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RF1LD_1RA0RC_0RD0LB_---1RE_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20240_13 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LG1LD_1LE---_0LF0LB_0RA0RA_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RG1RD_1RE---_0RF0RB_0LA0LA_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20240_14 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LB1LD_1RF---_1RG1RC_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
