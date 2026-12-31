(* SBC7_14759.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14759) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14759_00 : ~halts (TM_from_str "1RB0RD_1LC0LD_---1RB_1LG0RE_1RF1LB_1RG1RA_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F A [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14759_01 : ~halts (TM_from_str "1RB0RD_1LC0LD_0LF0RA_0RE0RG_1LC1RF_1RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14759_02 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RD0LB_0LA0RE_1RF1RC_0RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14759_03 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD0RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_14759_04 : ~halts (TM_from_str "1RB0RD_1LC0LE_0LD1RC_1RF0LE_1RD1LB_1RA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14759_05 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_0LE---_0RF1RB_1RG0RD_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14759_06 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_0LE---_0RF1RB_1RG0RF_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14759_07 : ~halts (TM_from_str "1RB0RD_1LC0LF_---1RD_1RA1RE_0LB0LA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14759_08 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE---_1RC1RF_0RG1RB_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14759_09 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE0RG_1RC1RF_0RD1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14759_10 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE0RG_1RC1RF_0RD1RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14759_11 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RG_1RC0RB_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14759_12 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RG_1RC0RB_1RG0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14759_13 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RG_1RC0RB_1RG1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_14759_14 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LD_1LB1RE_0LE0RF_0RG---_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA0RD_1RB1LE_0RE0LF_0LG---_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.
