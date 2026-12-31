(* SBC7_14804.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14804) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14804_00 : ~halts (TM_from_str "1RB0RE_0LC---_1RD1LC_1LG1RA_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14804_01 : ~halts (TM_from_str "1RB0RE_0LC---_1RD1LC_1LG1RA_0RF1RF_0RG0RE_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14804_02 : ~halts (TM_from_str "1RB0RE_0LC---_1RD1LC_1RA1RE_0RF0LF_1LG0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14804_03 : ~halts (TM_from_str "1RB0RE_0LC---_1RD1LC_1RA1RE_0RF0LF_1LG0LC_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14804_04 : ~halts (TM_from_str "1RB0RE_0LC---_1RE0LD_0LC1RF_0RF1RD_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14804_05 : ~halts (TM_from_str "1RB0RE_0LC---_1RF0LD_0LE1LD_0RF1RF_1LC0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14804_06 : ~halts (TM_from_str "1RB0RE_0LC---_1RF0LD_0RE0LF_1LF0RF_1LC0RG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_14804_07 : ~halts (TM_from_str "1RB0RE_0LC---_1RF0LD_1LE1LF_0RF0LF_1LC0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14804_08 : ~halts (TM_from_str "1RB0RE_0LC---_1RF1LD_1LE0RE_0LC1RG_0RD0LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1LF1RD_1RE0LE_0RC1LG_0LD0RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14804_09 : ~halts (TM_from_str "1RB0RE_0LC0LA_0RA0LD_1RE0LE_0RF0LE_1RG---_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14804_10 : ~halts (TM_from_str "1RB0RE_0LC0LA_0RA0LD_1RE0LE_0RF0LE_1RG---_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [0;1;0] [0] [0;0;1;1;0] [1;0;1;1;0] [0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14804_11 : ~halts (TM_from_str "1RB0RE_0LC0LA_0RA0LD_1RE0LE_0RF1RA_1RG---_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14804_12 : ~halts (TM_from_str "1RB0RE_0LC0LA_0RA0LD_1RE0LE_0RF1RA_1RG---_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [0;1;0] [0] [0;0;1;1;0] [1;0;1;1;0] [0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14804_13 : ~halts (TM_from_str "1RB0RE_0LC0LA_0RA0LD_1RE0LE_0RF1RG_1RG---_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14804_14 : ~halts (TM_from_str "1RB0RE_0LC0LA_0RA0LD_1RE0LE_1RF1RG_1LA---_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
