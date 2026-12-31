(* SBC7_15233.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15233) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15233_00 : ~halts (TM_from_str "1RB0RG_1RC0RF_0RD0LA_1LE1RB_0LB0RG_0LD---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15233_01 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LC0LD_1RE1RC_0LF0RA_0RE1LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15233_02 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LB_1RE0LE_0RA0LF_1LC0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RB_1LE0RE_0LA0RF_1RC0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;1;0;1;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15233_03 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LE0LE_1LB0LC_0RC0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15233_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15233_05 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15233_06 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15233_07 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1LA_1LF1LE_0LC0LD_1RG---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1RA_1RF1RE_0RC0RD_1LG---_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=111010 d1=111111 d1a=- *)
Lemma sbc7_15233_08 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RG_0RG0LE_---0LF_1LG1LD_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15233_09 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LC_1LE0RG_---1RF_0RA0LC_0LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15233_10 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LC_1RE0RG_0LF---_1LG0LC_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_15233_11 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1RA_1LE1RE_0LA0LF_0LB1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;1;0;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_15233_12 : ~halts (TM_from_str "1RB0RG_1RC0RG_0LD0RA_0RB1RE_1LF0LC_1RC0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15233_13 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD0LG_0LB0LE_1LA0LF_1LA---_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LG_1RD0RG_0RB0RE_1RA0RF_1RA---_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15233_14 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD0LG_0LB0LE_1LA1LF_0RD---_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LG_1RD0RG_0RB0RE_1RA1RF_0LD---_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
