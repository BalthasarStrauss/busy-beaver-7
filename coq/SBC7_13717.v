(* SBC7_13717.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13717) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13717_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LG1LD_1LE1LF_1RB1LA_0LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RG1RD_1RE1RF_1LB1RA_0RB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_13717_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_0RA0LE_1RF1RB_0RD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=111 d1=110 d1a=1 *)
Lemma sbc7_13717_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LD_1LE0LB_0RF1RG_0RC1LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [1] [0] [1] [1;1;1] [1;1;0] [0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13717_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RB0LD_1LA0LB_1RF1RC_0LE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13717_04 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RB0LD_1LA0LD_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13717_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RB0LD_1LA0LD_1RF1RC_0LE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=01111 d1a=01 *)
Lemma sbc7_13717_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RB1LD_1LA0LF_1RC0RF_1RG1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [0;1;1;0;1] [0;1;1;1;1] [1;0;0;1;1] [0;1] [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13717_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13717_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0RG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13717_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RG0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13717_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RG0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13717_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RG0LD_1LA0LD_1RF---_0RB0RG_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13717_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RG1LD_1LA1LF_1RB1LA_0LB0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1LG1RD_1RA1RF_1LB1RA_0RB0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13717_13 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RG1LD_1LA1LF_1RB1LE_0LB0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1LG1RD_1RA1RF_1LB1RE_0RB0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13717_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_---0LD_1LE0RA_1LA0LG_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_---0RD_1RE0LA_1RA0RG_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
