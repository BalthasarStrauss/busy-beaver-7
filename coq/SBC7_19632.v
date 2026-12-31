(* SBC7_19632.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19632) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19632_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LE_1LF0LA_0RB0RD_0LC---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RE_1RF0RA_0LB0LD_0RC---_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19632_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RC_0LE0LA_0LF---_0LC0LC_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LC_0RE0RA_0RF---_0RC0RC_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19632_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RC_0LE0LA_0LF---_1LA0LG_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LC_0RE0RA_0RF---_1RA0RG_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19632_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RC_0LE0LA_0LF---_1LA0RG_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LC_0RE0RA_0RF---_1RA0LG_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19632_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RC_0LE0LA_0LF---_1RE0LC_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LC_0RE0RA_0RF---_1LE0RC_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19632_05 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RC_1LE0LA_0LF---_1LA0RG_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LC_1RE0RA_0RF---_1RA0LG_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19632_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RF_0LC1LE_0RF---_0RB0RA_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F G [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19632_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0LA_1RG0LE_1LB0LF_0RA---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19632_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RF_1RE0LD_0LA0RF_1RB0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19632_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RF_1RE0LD_0LA0RF_1RB0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19632_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_---0LE_1LG0RB_0RB0LA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_19632_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0LA0LE_0LE1RD_0RB0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [0] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_19632_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0LA0LE_0LE1RD_0RB0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [0] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19632_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0LA0LE_0LE1RD_0RB0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19632_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0LA0LE_0LE1RD_0RB1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.
