(* SBC7_15644.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15644) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15644_00 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RF1RD_1LA0RE_0RB0LG_0RC0LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15644_01 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RF1RD_1LA0RE_0RB0LG_1RD0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15644_02 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RF1RD_1LA0RE_0RB1LC_---0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15644_03 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RF1RD_1LA0RE_0RB1LC_0RC0LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15644_04 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RF1RD_1LA0RE_0RB1LC_1LA0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15644_05 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RF1RD_1LA0RE_0RB1LC_1RD0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15644_06 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RF1RD_1LA0RE_0RB1LF_0RA0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15644_07 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RF1RD_1LA0RE_0RB1LF_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15644_08 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RF1RD_1LE0RE_0RB0LF_1LA0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15644_09 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RF1RD_1LE0RE_0RB1LC_1LA0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15644_10 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RG0RD_1LA0RE_0LF0RF_0LD---_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0LG0LD_1RA0LE_0RF0LF_0RD---_1LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15644_11 : ~halts (TM_from_str "1RB1LC_1LC0RG_1LF1RD_1LA0RE_0RB0LD_0RD1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_15644_12 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RD0LD_0LE0RF_0RC0LB_0RA---_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15644_13 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RE0LD_1LE0LA_1LB0RF_---1RA_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_1LE0RD_1RE0RA_1RB0LF_---1LA_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15644_14 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RE1LD_0RE---_0LB0LF_1LA0LC_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_1LE1RD_0LE---_0RB0RF_1RA0RC_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
