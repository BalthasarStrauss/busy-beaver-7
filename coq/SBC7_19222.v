(* SBC7_19222.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19222) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_19222_00 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RA1LD_0LE---_1LF0LE_1RB0LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_0LA1RD_0RE---_1RF0RE_1LB0RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19222_01 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RE0LD_1LA1RF_1RD1LE_0RA---_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F C [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_19222_02 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RE0LD_1LA1RF_1RD1RF_0RA---_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F C [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_19222_03 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD1LA_0RE1RF_0RB1RD_0LA0LF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_19222_04 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LE1LD_1RB0LC_0RF0LD_---1RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_1RE1RD_1LB0RC_0LF0RD_---1LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19222_05 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_0LE0LD_0RF1RB_1LA0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19222_06 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_0LE0LD_1RF1RB_0RA---_0LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19222_07 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_0LE0LD_1RF1RB_0RC0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19222_08 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_0LE0LD_1RF1RB_0RC0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19222_09 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_0LE0LD_1RF1RB_1LE0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19222_10 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_0RE0LD_0LF1LA_1LD0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19222_11 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_1LE1LF_1RF0LD_0RC0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19222_12 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_1RE0LD_0LF0RC_1RB1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19222_13 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC0LD_1RA1LF_0RB0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C G [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19222_14 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RG0LD_1RE0LD_0LF0RA_---1LD_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
