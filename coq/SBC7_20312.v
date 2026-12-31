(* SBC7_20312.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20312) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20312_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1LD_1LA0LB_0RE1RF_1LD0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20312_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1LD_1LA0LB_0RE1RF_1LG0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20312_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LA0LD_1RE0LB_1RA0LG_1LC0RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20312_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LA0LD_1RE0LB_1RA1RE_1LC0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20312_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LA0LD_1RE0LB_1RA1RE_1LC1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20312_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1RE0LG_1RA1LB_0RC---_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20312_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1RE0LG_1RA1LB_0RC---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20312_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_1RA0RB_0RA0RG_0LC---_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_20312_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LB_1LE0LG_1RA0LB_1RE0RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD1RB_1RE0RG_1LA0RB_1LE0LC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_20312_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LB_1LE1LC_1RA0LB_1RE0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD1RB_1RE1RC_1LA0RB_1LE0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20312_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LF0LD_1LA0LB_1RA1RA_0RG0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20312_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LF1LD_0LE---_1RF1LB_0RA0LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RF1RD_0RE---_1LF1RB_0LA0RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20312_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG0LD_0LE0LF_1RA1LG_1LC---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20312_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG0LD_0RE0LB_1RA1LG_1LC---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20312_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG0LD_0RE0LF_1RA1LG_1LC---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
