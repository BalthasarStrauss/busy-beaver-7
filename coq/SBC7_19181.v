(* SBC7_19181.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19181) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19181_00 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD1RC_1RF0LE_1RA0RF_0LB1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19181_01 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD1RC_1RG0LE_1RA0RF_0LB---_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19181_02 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LE0LD_1LA---_1LF0RF_1LA1RG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_1RE0RD_1RA---_1RF0LF_1RA1LG_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19181_03 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RB1RD_1LC1LE_1RA0LF_1LC0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19181_04 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RB1RD_1LC1LE_1RA0LF_1LC0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19181_05 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RB1RD_1LE0LC_1RA0LF_1LC0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19181_06 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RB1RD_1LE1LE_1RA0LF_1LC0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19181_07 : ~halts (TM_from_str "1RB0RG_0LC0RE_1RB1RD_1LE1LF_1RA0LF_1LC0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_19181_08 : ~halts (TM_from_str "1RB0RG_0LC0RF_0LA1LD_0LE1RA_1RE1LB_1RD1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_19181_09 : ~halts (TM_from_str "1RB0RG_0LC0RF_0LC1LD_0LE1RA_1RE1LB_1RD1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19181_10 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RA0RD_1LE---_0LF0LB_1RA0LG_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19181_11 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RA0RD_1LE---_0LF0LG_1RA0LG_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19181_12 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RA1RD_1LE---_0LB0LF_1RA0LG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19181_13 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RA1RD_1LE---_0LD0LF_1RA0LG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19181_14 : ~halts (TM_from_str "1RB0RG_0LC0RF_0RA1RD_1LE---_0LG0LF_1RA0LG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
