(* SBC7_13525.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13525) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13525_00 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1RC_1RE1RG_1LC0RF_0RB1LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13525_01 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LF1LD_0RB1LE_1RB1LG_0RG---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RF1RD_0LB1RE_1LB1RG_0LG---_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13525_02 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LF1LD_0RB1LE_1RB1LG_1LD---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RF1RD_0LB1RE_1LB1RG_1RD---_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13525_03 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LG1RB_0RE1RA_1RF0LB_1RC1LF_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13525_04 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LG1RD_1RF0RE_0LF---_1LA0RB_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LD_1RG1LD_1LF0LE_0RF---_1RA0LB_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13525_05 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13525_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13525_07 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13525_08 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13525_09 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13525_10 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13525_11 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13525_12 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13525_13 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13525_14 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
