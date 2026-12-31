(* SBC7_14991.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14991) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14991_00 : ~halts (TM_from_str "1RB0RF_0RC0LE_0RD0LA_1LE1RB_0LF0LG_1LG---_0LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14991_01 : ~halts (TM_from_str "1RB0RF_0RC0LE_0RD0LA_1LE1RB_0LF1LE_1LG---_0LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14991_02 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0LA_0RD1RE_1LA0RB_1LC1LG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14991_03 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0LA_0RD1RE_1LF0RB_1LC0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14991_04 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0LA_1RD1RE_1LF0RB_1LC0LG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14991_05 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RG_0LE1RF_1RD1LE_1RA1LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14991_06 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RG_0RB1RA_1LF0RB_1RC1LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14991_07 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1RA_0RB0LA_1RC0RD_0LG---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14991_08 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1RA_0RB0LA_1RF0RD_0LG---_0LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14991_09 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1RF_0LE1LF_1RF0LF_0RG---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14991_10 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1RG_0LE1RF_1RD1LE_1RA1LB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14991_11 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD---_1LB0RG_0LF0RB_1RB0LB_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14991_12 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD---_1LB0RG_0LF0RB_1RB0LB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14991_13 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD---_1LE0RA_1LG1LF_0LD0LF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD---_1RE0LA_1RG1RF_0RD0RF_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14991_14 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LE_1LB0LA_1LF---_0RD0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RE_1RB0RA_1RF---_0LD0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
