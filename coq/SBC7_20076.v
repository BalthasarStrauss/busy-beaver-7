(* SBC7_20076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20076_00 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD0LC_1RB0RE_0RB1LF_0LC---_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20076_01 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LC_1LE1RB_1LC1RF_---0RD_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20076_02 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RB_---1LF_1LB0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD0RE_1RC0LB_---1RF_1RB0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20076_03 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RF_1LC0LD_1RB0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20076_04 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RF_1LC0LD_1RB0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20076_05 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RF_1LC0LE_1RB0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20076_06 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RF_1LC0LE_1RB0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20076_07 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LF_0RE0RA_1LF0LB_1LC0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20076_08 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LF_1LE0RA_1RA0LC_1LC0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20076_09 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LF_1LE0RA_1RA0LF_1LC0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20076_10 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LF_1LE0RA_1RA1LA_1LC0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20076_11 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LF0LE_0RC---_1RG1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RF0RE_0LC---_1LG1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20076_12 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RA_1LE1LG_1RC1LF_1RE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LA_1RE1RG_1LC1RF_1LE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20076_13 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB1LF_1LE0RA_1RD1LG_---1RD_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB1RF_1RE0LA_1LD1RG_---1LD_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20076_14 : ~halts (TM_from_str "1RB1RC_0LA1LD_1RD0RC_0LE0RF_0LF1LA_1RA0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
