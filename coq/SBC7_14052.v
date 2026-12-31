(* SBC7_14052.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14052) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14052_00 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1RC_0RG1RE_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14052_01 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1RC_0RG1RG_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14052_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1RG_0RG0RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14052_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14052_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG1RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14052_05 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0RD_0RB0LB_1RD1RB_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14052_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0RD_1RC0RB_1LA0RB_0RG0RD_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14052_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0RD_1RC0RB_1LA0RB_1RG0RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14052_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0RD_1RC0RB_1LA0RB_1RG0RD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14052_09 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0RD_1RC0RB_1LA1RE_0RG0RD_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14052_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0RD_1RC0RB_1LA1RE_1RG0RD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14052_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0LD_0RE1LB_1RA0LF_0LD0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RF0RD_0LE1RB_1LA0RF_0RD0RG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14052_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0LD_0RE1LB_1RA0LF_0LD1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RF0RD_0LE1RB_1LA0RF_0RD1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14052_13 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0LD_1RE---_0RB0RG_0LG0LA_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14052_14 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0LD_1RE0LA_0RB---_0RG1RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
