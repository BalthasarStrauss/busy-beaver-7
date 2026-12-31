(* SBC7_16597.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16597) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16597_00 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LG0LD_1LE0RD_0RF1RE_0RA0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1101 d1a=- *)
Lemma sbc7_16597_01 : ~halts (TM_from_str "1RB1RA_1LC0LF_---0LD_1LE1LG_0RA0RG_1RE1RF_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_16597_02 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RA0LD_1LE0LG_0LF0LD_0RC1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_16597_03 : ~halts (TM_from_str "1RB1RA_1LC0LF_1LF0RD_0LG0RE_1RC0RG_1RC0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_1RF0LD_0RG0LE_1LC0LG_1LC0RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16597_04 : ~halts (TM_from_str "1RB1RA_1LC0LF_1LF0RD_0RE0LD_0LC0RG_1RE0LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16597_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0RA_1LF0LG_1RA1LD_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0LA_1RF0RG_1LA1RD_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16597_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LD_1RF0LG_0RB1LF_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE1RD_1LF0RG_0LB1RF_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16597_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE1LF_0RA0RB_1LG0LG_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1RE1RF_0LA0LB_1RG0RG_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=01 *)
Lemma sbc7_16597_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1RE1LF_1RB0LD_1LE1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1LE1RF_1LB0RD_1RE1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16597_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE0RC_1LA0LF_0LG1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE0LC_1RA0RF_0RG1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16597_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_0RA0LF_0LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_0LA0RF_0RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16597_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LB_1RA0LF_0LC0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RB_1LA0RF_0RC0LG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16597_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LD_1LE1LE_1LA0LF_0LG1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RD_1RE1RE_1RA0RF_0RG1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16597_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD1LD_0RA1LE_---0LF_0LB0LG_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD1RD_0LA1RE_---0RF_0RB0RG_1RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16597_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LB1LE_1LF0LF_0RG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE1RD_1RB1RE_1RF0RF_0LG0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
