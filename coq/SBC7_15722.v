(* SBC7_15722.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15722) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15722_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0RA_1LA1LF_0LG---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0LA_1RA1RF_0RG---_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15722_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0RC_1LA1LF_0LG---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0LC_1RA1RF_0RG---_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15722_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0RD_1LA1LF_0LG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0LD_1RA1RF_0RG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15722_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_0LA1LB_0RF0LA_0LA1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15722_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_0LA1LB_1RF0RG_0RC1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15722_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_0LA1RF_0LD---_1RG0RE_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15722_06 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_0LA1RF_0RD0RG_0LB0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15722_07 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_0LA1RF_0RD1RD_0LB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15722_08 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_0LA1RF_0RD1RG_0LB0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15722_09 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_0LA1RG_1RF---_1RA1LB_0LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15722_10 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_1LE1LG_0RF0RF_1LA0LF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B F [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15722_11 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RG_0LE---_1LF0LC_1RC0RA_0LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15722_12 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RG_0LE---_1LF0LC_1RF0RA_0LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15722_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1RA_0LA1RE_0RF1LE_1LD1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15722_14 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1RA_0LA1RE_0RG0LF_0RA0LE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
