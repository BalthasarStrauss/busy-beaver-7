(* SBC7_18136.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18136) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18136_00 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD---_0RF0RB_1LF0RG_0LG0LD_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18136_01 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD1RG_0LA1LE_0RF0RF_0RB0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18136_02 : ~halts (TM_from_str "1RB0LC_0LA---_0RD0LG_1LE0RA_1RF0LB_1RD0RG_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18136_03 : ~halts (TM_from_str "1RB0LC_0LA---_0RD0RB_1LE1RG_0LF0RC_1RC0RB_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18136_04 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LB_1LE1RG_0LF0RC_1RC0RB_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18136_05 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LG_1RE1RC_0RF1RF_1RA0RE_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18136_06 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1RE_1RC0LG_1LF1RE_0RA0RG_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18136_07 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1RF_0LE1LD_1RE1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_18136_08 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LE_0RE0LB_0RF0LE_1RG1RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18136_09 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LE_0RE0LB_0RF1RA_1RG0RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_18136_10 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LE_0RE0LB_0RF1RA_1RG1RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_18136_11 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LE_0RE0LB_0RF1RG_1LD1RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18136_12 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LC_1RE1LA_1RA1RF_0RE0LG_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_18136_13 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LD_1RE0LA_0RF0LE_1RG1RB_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [0] [0] [1;0;0] [0] [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18136_14 : ~halts (TM_from_str "1RB0LC_0LA0LD_1RD1LB_0LE---_0RF1RE_0RG0RE_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
