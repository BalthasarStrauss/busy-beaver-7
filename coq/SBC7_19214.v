(* SBC7_19214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19214_00 : ~halts (TM_from_str "1RB0RG_1LC---_1LE0RD_1RC1LD_1RC1LF_1LG1LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RE0LD_1LC1RD_1LC1RF_1RG1RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19214_01 : ~halts (TM_from_str "1RB0RG_1LC---_1LE0RD_1RC1LE_1RC1LF_1LG1LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RE0LD_1LC1RE_1LC1RF_1RG1RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19214_02 : ~halts (TM_from_str "1RB0RG_1LC---_1LF0LD_0RE0RG_0LC0LB_1RA1LE_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RF0RD_0LE0LG_0RC0RB_1LA1RE_1LD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19214_03 : ~halts (TM_from_str "1RB0RG_1LC---_1LG1RD_1RF0LE_0RA0LF_0RC1LA_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19214_04 : ~halts (TM_from_str "1RB0RG_1LC---_1LG1RD_1RF0LE_0RC0LF_0RC1LA_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19214_05 : ~halts (TM_from_str "1RB0RG_1LC---_1RA1RD_1RF0LE_1LD1LE_1LE0RC_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19214_06 : ~halts (TM_from_str "1RB0RG_1LC---_1RD1LD_1LE0LG_0RF0LE_0LB1RA_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1LD1RD_1RE0RG_0LF0RE_0RB1LA_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19214_07 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LD_1RA0RF_1RA1RD_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19214_08 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LE_0LA0RF_1RA1RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19214_09 : ~halts (TM_from_str "1RB0RG_1LC---_1RG1LD_1LE0LG_0RF0LE_0LB1RA_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1LG1RD_1RE0RG_0LF0RE_0RB1LA_1LE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19214_10 : ~halts (TM_from_str "1RB0RG_1LC0LA_1LE1RD_0RF1LE_1RF0LE_0LC1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19214_11 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RD0LC_0LE1RA_1LC1RF_0RD1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19214_12 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RD0LC_0RE---_0LF1RA_1LG0RD_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19214_13 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RD0LC_0RE1RA_0LF1RA_1LC0RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19214_14 : ~halts (TM_from_str "1RB0RG_1LC0LB_0LD1LA_1LE1RF_0RD---_1RG1LF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_0RD1RA_1RE1LF_0LD---_1LG1RF_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
