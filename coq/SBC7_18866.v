(* SBC7_18866.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18866) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18866_00 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0RE0LE_1RB1LF_0LE1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18866_01 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RF_0LE1RF_1RB1LD_1RB0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18866_02 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RF_1RE0LF_0RC1LD_1RB0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18866_03 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RF_1RE0LF_1RC1LD_1RB0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18866_04 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LD_1RE1LF_0LD---_1LG0LD_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18866_05 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RG_1LE1LE_1LF0LD_1RB0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18866_06 : ~halts (TM_from_str "1RB0RB_0RC1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18866_07 : ~halts (TM_from_str "1RB0RB_0RC1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18866_08 : ~halts (TM_from_str "1RB0RB_0RC1RD_0LD---_0RE0RA_1LF0LE_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18866_09 : ~halts (TM_from_str "1RB0RB_0RC1RD_0LD---_1RE0RA_0LF0LF_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18866_10 : ~halts (TM_from_str "1RB0RB_0RC1RD_0LD---_1RE0RA_1RF0LG_0LE1RD_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18866_11 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LA---_1RE0RA_0LE0LF_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18866_12 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD---_0RE0RA_1LF0LE_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18866_13 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD---_1RE0RA_0LA0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18866_14 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD---_1RE0RA_0LA0LF_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
