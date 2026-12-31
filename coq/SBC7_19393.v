(* SBC7_19393.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19393) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_19393_00 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD0LA_1RE0RG_1RB0RF_0RB1LF_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19393_01 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LA_1RE1LG_0RF0LB_1LB1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_0RD1RA_1LE1RG_0LF0RB_1RB1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19393_02 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LF_1RE1LG_0RF0LB_1LB1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_0RD1RF_1LE1RG_0LF0RB_1RB1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19393_03 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LC_1RE0LA_1RF0RG_1LC0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19393_04 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LC_1RE0LC_1RF0RG_1LC0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19393_05 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LC_1RE0LF_1RF0RG_1LC0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19393_06 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LC_1RE1LG_1LC0RF_1RD0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19393_07 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LC_1RE1LG_1LC0RF_1RD0LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19393_08 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LC_1RE1LG_1LC0RF_1RD0LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19393_09 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LC_1RE1LG_1LF0RF_1RD0LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19393_10 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF0LG_1LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF0RG_1RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19393_11 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF0LG_1LC1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF0RG_1RC1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19393_12 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF0LG_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF0RG_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19393_13 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF1LG_1LC1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF1RG_1RC1RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19393_14 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF1LG_1LC1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF1RG_1RC1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
