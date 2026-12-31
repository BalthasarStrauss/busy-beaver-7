(* SBC7_19216.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19216) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19216_00 : ~halts (TM_from_str "1RB0RG_1LC0LD_1LA1RB_1RE0RD_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_1RA1LB_1LE0LD_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19216_01 : ~halts (TM_from_str "1RB0RG_1LC0LD_1LF0RD_1LA1RE_0RC0LB_1LA0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_1RF0LD_1RA1LE_0LC0RB_1RA0RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19216_02 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RB0LB_1LC1RE_0RF0LG_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19216_03 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RB0LB_1LC1RE_0RF0LG_1RA0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19216_04 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RB0LB_1LC1RE_0RF0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19216_05 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RB0LB_1LC1RE_0RF0RF_1RA0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19216_06 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE1RB_0LA0RC_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_1LE1LB_0RA0LC_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19216_07 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE1RB_1RE0RC_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_1LE1LB_1LE0LC_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19216_08 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE1RB_1RE0RD_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_1LE1LB_1LE0LD_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19216_09 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF0LD_0RA1LE_1LB---_0RD0RA_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19216_10 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF0LD_0RA1LE_1LB---_0RD0RA_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19216_11 : ~halts (TM_from_str "1RB0RG_1LC0LE_---0RD_1LE1RD_1RF0LD_0LA1RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19216_12 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LD0RD_0LF1LE_1RC1LG_0LA---_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1RD0LD_0RF1RE_1LC1RG_0RA---_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19216_13 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB0LD_1LB0RA_0LC1RF_0RA0RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB0RD_1RB0LA_0RC1LF_0LA0LC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19216_14 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB0LD_1LB0RC_0LC1RF_0RA0RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB0RD_1RB0LC_0RC1LF_0LA0LC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
