(* SBC7_13310.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13310) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13310_00 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_1LG0RE_1RF1RA_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13310_01 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_1LG0RE_1RF1RF_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13310_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE1RD_0RB0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13310_03 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LF1RD_1RE1LD_0RC0RC_1LG0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RF1LD_1LE1RD_0LC0LC_1RG0RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13310_04 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG0RD_0LB1RE_1RF---_0RC0RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RG0LD_0RB1LE_1LF---_0LC0LC_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13310_05 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG1LD_1RE1RA_0RF0RF_1LB1RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RG1RD_1LE1LA_0LF0LF_1RB1LD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A G [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13310_06 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD1RA_1LG1LE_0LF0RE_1RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1LC_0RD1LA_1RG1RE_0RF0LE_1LA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=11 d1=10 d1a=- *)
Lemma sbc7_13310_07 : ~halts (TM_from_str "1RB0LB_1LA1RC_0RD---_1RF1LE_1LD0RF_0RA1RG_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [1;1] [1;0] [1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13310_08 : ~halts (TM_from_str "1RB0LB_1LB1LC_0LD1LC_1RD1RE_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13310_09 : ~halts (TM_from_str "1RB0LB_1LB1RC_0LD1LC_1RD1RE_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13310_10 : ~halts (TM_from_str "1RB0LB_1LB1RC_0LD1LC_1RD1RE_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_13310_11 : ~halts (TM_from_str "1RB0LB_1LB1RC_1RE1LD_0LF0LC_0RB0LG_---0LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RB1LC_1LE1RD_0RF0RC_0LB0RG_---0RG_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13310_12 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD0LE_0RF1RF_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13310_13 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0LF_0RG1RF_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13310_14 : ~halts (TM_from_str "1RB0LB_1LC---_0LD1LC_1RD1RE_0RA0RF_1LG0LG_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
