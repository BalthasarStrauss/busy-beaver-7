(* SBC7_17220.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17220) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17220_00 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LA_1RA0LE_0LD1RC_---1RG_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17220_01 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LB_0LF0RE_0LD1RD_1RG1LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;0;0] [1] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17220_02 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LF_1RB0LE_1LG0LF_0RE0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RF_1LB0RE_1RG0RF_0LE0RB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17220_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD---_1LE0RG_1LA0RA_0RD0LF_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17220_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD---_1LE0RG_1LA0RA_0RD0LF_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17220_05 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0LE_1LC---_1RA1LE_0RC0RG_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17220_06 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0LG_0RE1RA_0LF---_0LC0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17220_07 : ~halts (TM_from_str "1RB1RF_1RC0RB_0RD0RD_1LE1RA_0LA0LC_0LG---_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17220_08 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD0LD_1RG0RE_0RA1LF_0LC---_0LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_17220_09 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD0LE_1RF0LC_0LB0RG_1RC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17220_10 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD1LE_1RG0LC_0LF0RG_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17220_11 : ~halts (TM_from_str "1RB1RF_1RC0RB_1RD0LA_1RE1LA_0LD---_0RG1LF_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17220_12 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD---_0LF0LE_0RA1LD_1RG1LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17220_13 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD---_0LF0LE_0RA1RD_1RG1LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_17220_14 : ~halts (TM_from_str "1RB1RF_1RC0RC_0RD0RA_0LE1RA_0LA0LG_1LE---_1RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.
