(* SBC7_19263.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19263) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19263_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LF0LD_0LE1RD_1LB1LF_0RA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RF0RD_0RE1LD_1RB1RF_0LA0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19263_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LF0LD_1LE0LD_1RF1LF_0RA0LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RF0RD_1RE0RD_1LF1RF_0LA0RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19263_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LF0LD_1LE0LD_1RF1LF_0RA0LB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RF0RD_1RE0RD_1LF1RF_0LA0RB_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19263_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LF0LD_1LE0LD_1RF1LF_0RA0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RF0RD_1RE0RD_1LF1RF_0LA0RB_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19263_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RB1RD_1RC1LE_0LD0LE_0RA0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19263_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RD0LD_0RB1LE_0LF0RA_1RD1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19263_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_0LE1LD_1RA1RF_0RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19263_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1RE0LB_1LC0RB_0LA0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_1LE0RB_1RC0LB_0RA0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19263_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1RE0LC_0RF0RF_1LE1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_19263_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_0LE0LB_1RC---_1LC0RE_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [0;1;0;1] [0] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19263_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_0LE1RE_0RF1RA_1LE0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19263_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_1LE1LC_1RB1RC_0RA0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19263_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_1LE1LC_1RB1RC_0RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19263_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_1LE1LC_1RB1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19263_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RA0LD_1LE1LC_1RB1RF_0RA0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
