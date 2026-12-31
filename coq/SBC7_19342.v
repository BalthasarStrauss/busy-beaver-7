(* SBC7_19342.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19342) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19342_00 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LD0LD_1RE1LB_1RA0RG_---0RG_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19342_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LA1LD_0RE---_1RG0LF_0LG0RB_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19342_02 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LE0LD_0LC---_0RA1LF_0LG1LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1RE0RD_0RC---_0LA1RF_0RG1RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19342_03 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RE0LD_1RE1LB_1RA0RG_---0RG_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19342_04 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RE1LD_0LB0LB_0RA0RE_0RD0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A E [0] [0] [1;1;0] [0] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19342_05 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RB1LD_1LE1LB_1LF0RF_0RA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LB1RD_1RE1RB_1RF0LF_0LA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19342_06 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RF1LD_1LE0LC_1LF0RF_0RA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LF1RD_1RE0RC_1RF0LF_0LA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19342_07 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RF0RD_1LE0LD_0LB0LB_0RA0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G F [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19342_08 : ~halts (TM_from_str "1RB1LA_1RC0LC_0RD0RF_1LE0RB_0LA0LD_1RG---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19342_09 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD0LA_0RE0RG_1RF1LA_1LA1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_19342_10 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LB1RF_0RF1LE_0LA0LA_1RG---_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B G [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19342_11 : ~halts (TM_from_str "1RB1LA_1RC0LD_0RD1RF_0LE0LA_1LA0RD_0RB0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;1;1] [0] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19342_12 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LB1LF_0LA0RE_0LF1RG_1LB1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RD_1RB1RF_0RA0LE_0RF1LG_1RB1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_19342_13 : ~halts (TM_from_str "1RB1LA_1RC0LE_0LD1RF_0LA0LA_0RF1LD_1RG---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G B [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_19342_14 : ~halts (TM_from_str "1RB1LA_1RC0LE_0LD1RF_1RE0LA_0RF1LD_1RG---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B G [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.
