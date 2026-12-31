(* SBC7_14001.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14001) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14001_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0RA_0RF1LE_1LD1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_14001_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0RB_1RE1LF_0LA0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;1] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;1;0;1] [0;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14001_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0RF_0RF1LD_0LB0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14001_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0RF_0RF1LD_1LD0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14001_04 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0RF_0RF1LD_1LD0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14001_05 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0RF_0RF1LD_1RG0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14001_06 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0RF_1RF1LD_1LF0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14001_07 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0RF_1RF1LD_1LF0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14001_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA1RF_0RF1LD_1LD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14001_09 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0RA---_1RF0LG_1LF0LA_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14001_10 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0RE---_0RC1LF_0LA1RG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14001_11 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0RE0LF_0RC1LF_0LA0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14001_12 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0RE0LG_0RC1LF_0LA---_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14001_13 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0RE0RA_0RC1LF_0LA1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14001_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0RE0RB_1RC1LF_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
