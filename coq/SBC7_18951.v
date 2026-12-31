(* SBC7_18951.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18951) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18951_00 : ~halts (TM_from_str "1RB0RD_0RC0LF_1RD1RA_1LE---_1RG1RF_1LE1LB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18951_01 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1LF_0LE1RB_1RB1LC_0RA---_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1RF_0RE1LB_1LB1RC_0LA---_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18951_02 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1LF_0LE1RB_1RB1LC_0RA---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1RF_0RE1LB_1LB1RC_0LA---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18951_03 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RE_0LE0RF_1RF0LB_0RC1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18951_04 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RE_0LE0RG_1RF0LB_0RC1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18951_05 : ~halts (TM_from_str "1RB0RD_0RC0LG_1RD0RA_0LE1RC_---1LF_0LG1LF_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18951_06 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LD_0RE0RB_0LF0RB_1LG---_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18951_07 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LF_0RE0RB_0LF0RB_1LG---_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18951_08 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LF_0RE0RB_1LB0RB_1LG---_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18951_09 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LF_1LE0RB_0RA0LF_1LG---_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18951_10 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LF_1LE0RB_0RA1LB_1LG---_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18951_11 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LF_1LE0RB_1RE1LB_1LG---_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18951_12 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0LG_0RE0RB_0LF0RB_1LC0LG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18951_13 : ~halts (TM_from_str "1RB0RD_0RC0RB_0LD1RG_1LE0LD_0LF0RD_1LA0RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18951_14 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_0LF0LF_0LG0LB_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.
