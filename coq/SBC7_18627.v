(* SBC7_18627.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18627) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18627_00 : ~halts (TM_from_str "1RB0LE_1LB1RC_1LF0RD_0LE1RA_0RC1LF_0LA0LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18627_01 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD0RC_1LA0RE_1RC1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18627_02 : ~halts (TM_from_str "1RB0LE_1LC---_0LB1LD_1LE0LF_1RF0RC_0RG1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18627_03 : ~halts (TM_from_str "1RB0LE_1LC---_0LB1LD_1LE1RA_1RF0RC_0RG1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18627_04 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RE1RG_1RF0RD_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18627_05 : ~halts (TM_from_str "1RB0LE_1LC---_0LF1LD_1RA0RE_1RG1LC_1LE1RD_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18627_06 : ~halts (TM_from_str "1RB0LE_1LC---_1RA0LD_1RE1LG_1RF0RE_1LC0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18627_07 : ~halts (TM_from_str "1RB0LE_1LC---_1RE0LD_1LC1LG_1RF0RE_1RG0RB_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18627_08 : ~halts (TM_from_str "1RB0LE_1LC---_1RE0LD_1LC1LG_1RF0RE_1RG0RD_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18627_09 : ~halts (TM_from_str "1RB0LE_1LC---_1RF1LD_0LE0RC_1LC1RG_1RE0RF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18627_10 : ~halts (TM_from_str "1RB0LE_1LC---_1RF1LD_0LE1LG_1LC1RG_1RE0RF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18627_11 : ~halts (TM_from_str "1RB0LE_1LC---_1RG1RD_0RE0LE_0RF1LF_1RC0LA_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18627_12 : ~halts (TM_from_str "1RB0LE_1LC0LA_0LD0LD_1RE1RG_0RF0RE_1LG1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18627_13 : ~halts (TM_from_str "1RB0LE_1LC0LA_0RB0LD_1RE1RG_0RF0RE_1LG1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18627_14 : ~halts (TM_from_str "1RB0LE_1LC0LA_0RD0LD_1RE1RG_0RF0RE_1LG1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
