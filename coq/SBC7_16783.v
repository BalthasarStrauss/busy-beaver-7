(* SBC7_16783.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16783) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16783_00 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_1LC0RE_0LF0LB_1LD---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16783_01 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_1LC0RE_0LF0LD_1LD---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16783_02 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_1LC0RE_0LF1LG_1LD---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16783_03 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_1LC1RE_0LF---_0LD1LB_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_16783_04 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_1LE1LB_0LF---_1RC1RC_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_16783_05 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_1LE1LB_0LF---_1RF1RC_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16783_06 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_1RE1LB_0LF---_0LB1LC_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16783_07 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0RD_---1LE_0LF0RE_1LC0LE_0RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16783_08 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RE0LD_0RB0LA_0LC0RF_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_16783_09 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RE0LD_0RD1LE_0LB0RF_1RA1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16783_10 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RE0LD_1LE1LF_0RA0LF_0LC0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LE0RD_1RE1RF_0LA0RF_0RC0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16783_11 : ~halts (TM_from_str "1RB1RC_1LC1LA_0LE0RD_1RC1LC_0LF0RA_1LD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RA_0RE0LD_1LC1RC_0RF0LA_1RD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16783_12 : ~halts (TM_from_str "1RB1RC_1LC1LA_0RG0LD_1RE0LA_0RF1LA_1LG1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16783_13 : ~halts (TM_from_str "1RB1RC_1LC1LA_1LE0RD_1RF0LC_1RB0LE_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16783_14 : ~halts (TM_from_str "1RB1RC_1LC1LA_1RE0LD_1LC1RF_1LF0RA_0RG---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
