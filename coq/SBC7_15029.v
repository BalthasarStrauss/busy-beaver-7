(* SBC7_15029.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15029) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15029_00 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1LC0LF_1RD1RA_0LA1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15029_01 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RF0LD_1RE0LG_0RB---_1LG0RF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_1LF0RD_1LE0RG_0LB---_1RG0LF_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15029_02 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RF0LD_1RE0LG_0RB---_1LG1RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_1LF0RD_1LE0RG_0LB---_1RG1LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15029_03 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RG0LD_0LE---_1RF0LF_0RA1RC_1LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15029_04 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RG0LD_0LE---_1RF0LF_0RA1RD_1LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15029_05 : ~halts (TM_from_str "1RB0RF_1LC0RD_---0LD_1RE1LF_1RB0RA_1LG0LB_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15029_06 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD0LC_1LE0RC_1RA1RG_0RA---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15029_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD0LC_1LE0RG_1RA1RF_0RA0LF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15029_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD0LD_1RA1LE_0RE0LF_0LG---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_15029_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD1LC_1RE0LB_0RA1RD_1RG1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15029_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1LA0LB_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15029_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1LA0LB_0RB1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15029_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1LA0LF_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15029_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1LA0LF_0RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15029_14 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1LA0LF_0RB1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
