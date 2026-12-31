(* SBC7_15778.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15778) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15778_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LG0RD_0LG0LE_1LA0LC_0RB1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RG0LD_0RG0RE_1RA0RC_0LB1RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15778_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC0RA_0LE0RC_1LC0LG_1RA0LE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15778_02 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC0RA_1LE0RG_0RF1RB_0RD0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15778_03 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC0RA_1LE1RG_0RF1RB_0RD0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15778_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC1RA_0RE1LD_---0LB_1RG1RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15778_05 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RD0LC_1LE0RG_---0RF_1RA0LB_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15778_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RD0LC_1RE1LA_---0LD_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15778_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RD0RA_1LE0RG_0RF1RB_0RD0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15778_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RD0RA_1LE1RG_0RF1RB_0RD0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15778_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RD1RD_0LG0RE_1LF0RB_0LA---_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1LD1LD_0RG0LE_1RF0LB_0RA---_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15778_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RE0LD_1LC0RE_0LC0RA_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15778_11 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RF0RA_0LE---_1LA0LG_0RB1LG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1LF0LA_0RE---_1RA0RG_0LB1RG_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15778_12 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RG1LD_0RD1RE_0RB0LF_0RC1LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15778_13 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RG1RA_---1LE_0RF1RB_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15778_14 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RG1RA_---1LE_0RF1RB_0RG0LB_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
