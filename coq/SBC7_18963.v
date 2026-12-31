(* SBC7_18963.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18963) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18963_00 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LF1LD_0RB1RG_1RA0LB_1LA---_1LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18963_01 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LF1LD_0RB1RG_1RA0LB_1LA---_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18963_02 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LG1LD_0RB1RF_1RA0LF_1LC0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18963_03 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LC_1RB0LE_1LC1RF_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18963_04 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LC_1RB0LE_1LC1RF_0LA1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RA1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18963_05 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RE0RD_---1LB_1RG0LF_0RB1LA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18963_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD0LC_0RE1RB_1LA0RF_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18963_07 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD0LC_0RE1RB_1LA0RG_1RA0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18963_08 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD0LC_0RE1RG_1LA0RF_1RA0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18963_09 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD0LC_0RE1RG_1LA0RF_1RA0LC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18963_10 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD0LC_0RE1RG_1LA0RF_1RA0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18963_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD0LC_0RE1RG_1LA0RF_1RA0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18963_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB1LC_1LA0LB_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18963_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB1LC_1LA0LE_1RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18963_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB1LC_1LA0LE_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
