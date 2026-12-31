(* SBC7_15244.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15244) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15244_00 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LB_1RE0RG_1RF1RF_1RB0RD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15244_01 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1RE_0LE---_0RG0LF_0RC1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15244_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD---_0LE1LE_0RG1RF_1LD0RD_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15244_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD---_1LD0LE_0LF1RF_0RG1RD_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15244_04 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD---_1LE0LE_0RG1RF_0RD1LD_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15244_05 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD---_1LE0RE_0RB0LF_0LG1RG_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15244_06 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD---_1LE0RG_0LF1LF_0RG1RD_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15244_07 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD---_1LE0RG_0RA1LF_0RG1RD_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15244_08 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD---_1LE0RG_1RB1LF_0RG1RD_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15244_09 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD---_1LE0RG_1RG1LF_0RG1RD_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15244_10 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD0LG_1LE0LG_0RC0LF_1LC---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1LD0RG_1RE0RG_0LC0RF_1RC---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15244_11 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0LF_1LE1LD_0RA0LC_1LG0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0RF_1RE1RD_0LA0RC_1RG0LE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15244_12 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1LE_0RE0RC_0RF0LA_0LB0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15244_13 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1LE_0RE0RC_0RF0LA_0LB1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15244_14 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1LE_0RE0RC_0RF0LA_1LB0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
