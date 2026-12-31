(* SBC7_15248.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15248) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15248_00 : ~halts (TM_from_str "1RB1LA_0LC0RF_0RG0LD_1LE---_0RA0LB_1LC0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LF_0LG0RD_1RE---_0LA0RB_1RC0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15248_01 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LE0RD_0RB0LC_0RA1LG_1RC---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15248_02 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LE0RD_0RB0LD_0RA1LG_1RC---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15248_03 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RE1LD_1LB0LF_0RD1LA_0RC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LF_1LE1RD_1RB0RF_0LD1RA_0LC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15248_04 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LA1RD_1RE---_1RF0RD_1LA0RB_1LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15248_05 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LF0LD_0RE---_1LC0RA_0RA0LB_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_1RF0RD_0LE---_1RC0LA_0LA0RB_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15248_06 : ~halts (TM_from_str "1RB1LA_0LC1LE_0RE1LD_1RE1LA_---0RF_1RG0LA_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15248_07 : ~halts (TM_from_str "1RB1LA_0LC1RC_1RE1LD_1RA0LA_---0RF_0RD0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15248_08 : ~halts (TM_from_str "1RB1LA_0LC1RC_1RE1LD_1RA0LA_1RD0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15248_09 : ~halts (TM_from_str "1RB1LA_0LC1RC_1RE1LD_1RA0LA_1RD0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15248_10 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LA0RD_1RE0LG_1RF---_1LA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15248_11 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LF0LD_0RE0RG_1LB0RA_1RF1LE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15248_12 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LF0LD_0RE0RG_1LB0RA_1RF1LE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15248_13 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LB_0LC0RF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15248_14 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LB_0LC0RF_1RD1RG_1RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
