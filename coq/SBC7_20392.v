(* SBC7_20392.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20392) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20392_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_1RC0LB_1RA0RB_1RA1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20392_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_1RC0LB_1RA0RB_1RA1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20392_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_1RC0LG_1RA0RB_1RA1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20392_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA0LD_1LE0LB_1RB1RA_1RE1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20392_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA0LD_1LE0RB_1RB0LF_0LC1LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_0LA0RD_1RE0LB_1LB0RF_0RC1RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20392_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA0LD_1LE1LD_0RF1RF_0RA0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [1] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20392_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA0LD_1LE1LG_1RB0LB_1RE0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20392_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA0LD_1LE1LG_1RB0LB_1RE1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_20392_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_20392_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20392_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RF0LD_0LE1LC_1RF1RE_1RA0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20392_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_0LE0LE_1RA1LF_0RD0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD0RC_0RE0RE_1LA1RF_0LD0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20392_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LD_1RE0RF_0LF0RA_0RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20392_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0LB---_1RF0LG_0RA0RA_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A B [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20392_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0LC0LF_1LF0LA_0RA0RD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_0RC0RF_1RF0RA_0LA0LD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
