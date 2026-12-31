(* SBC7_17107.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17107) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17107_00 : ~halts (TM_from_str "1RB1RE_1RC0RE_0LD1RE_1RF0LC_1LD1RG_1RA0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17107_01 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0RA_0LG0RE_0RC0RF_0LC---_1LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17107_02 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD---_0RB1LA_0RF1LE_1RG0LB_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17107_03 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD0LD_0LG1LE_1RA1LB_0RE0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17107_04 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD0LD_1RA1LD_1RB1LC_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_17107_05 : ~halts (TM_from_str "1RB1RE_1RC0RF_0RD0LB_1LE1RA_1LF---_0RC1RG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_17107_06 : ~halts (TM_from_str "1RB1RE_1RC0RF_0RD0LB_1LE1RA_1LF0RG_0RC0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17107_07 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD---_1LA0RE_0RF0LE_1LD1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17107_08 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0RD_1LA0LE_0LD0LF_0RB1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17107_09 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0RE_0RF0LC_1LA0RG_0RB0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=001111 d1a=001 *)
Lemma sbc7_17107_10 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD1LG_1LA1LE_0LG0RF_---0LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD1RG_1RA1RE_0RG0LF_---0RE_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [0;1;0] [1] [1;1;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17107_11 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD0LF_0RB1LE_1RA0LC_1LB1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17107_12 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD1RA_1LB1LD_0RC0RF_1LE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17107_13 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD1RE_0LA1LD_0RF0RB_0RD0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17107_14 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD1RE_0LA1LD_0RF0RB_1RB0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
