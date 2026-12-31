(* SBC7_19036.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19036) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19036_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_0RC1LA_1RC1LB_0RG---_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_0LC1RA_1LC1RB_0LG---_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19036_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_0RC1LA_1RC1LB_0RG---_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_0LC1RA_1LC1RB_0LG---_1LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19036_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_1LE---_1RB0LF_1LC1RG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_1RE---_1LB0RF_1RC1LG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19036_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_1LE---_1RB0LF_1LC1RG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_1RE---_1LB0RF_1RC1LG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19036_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LF1LD_1LE---_0LC0LG_1RB1LA_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RF1RD_1RE---_0RC0RG_1LB1RA_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19036_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LF1LD_1LE---_0LC0LG_1RB1LF_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RF1RD_1RE---_0RC0RG_1LB1RF_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19036_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LG0LD_0RE0LB_0RB0RD_1RA1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19036_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LB1RB_---0RA_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19036_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LB_1RB---_0RG0LB_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19036_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LB_1RB---_0RG0LB_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19036_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LB_1RB---_0RG0LD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19036_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LB_1RB---_0RG0LD_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19036_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LB_1RB---_0RG1RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19036_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LB_1RB---_0RG1RG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19036_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LD_1RB---_0RG0LB_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
