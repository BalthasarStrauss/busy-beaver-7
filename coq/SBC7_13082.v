(* SBC7_13082.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13082) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_13082_00 : ~halts (TM_from_str "1RB---_1LC0LG_0RF0LD_1LE0LA_0LC1LF_1RB0LG_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13082_01 : ~halts (TM_from_str "1RB---_1LC0LG_0RF0LD_1LE0LA_0RE1LF_1RB0LG_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13082_02 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1RC_0LF1RE_0LB0RC_0LA1LE_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1LC_0RF1LE_0RB0LC_0RA1RE_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13082_03 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1LA0RE_1RF1RA_0RD1RF_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13082_04 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0RE0RB_0RF0LB_1LD0RA_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13082_05 : ~halts (TM_from_str "1RB---_1LC0RA_1RE0LD_1LE1LG_0RF0LG_1RB1RC_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LE0RD_1RE1RG_0LF0RG_1LB1LC_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13082_06 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1RA0LG_1LF1RF_0RD0RG_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13082_07 : ~halts (TM_from_str "1RB---_1LC0RC_0LD0RC_1RE1LF_0RB0LG_0LE0RG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE0LG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13082_08 : ~halts (TM_from_str "1RB---_1LC0RC_0LD0RC_1RE1LF_0RB1RG_0LE0LA_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RD0LC_1LE1RF_0LB1LG_0RE0RA_0RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13082_09 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0LE0LC_1RF1LG_0RB0LA_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0RE0RC_1LF1RG_0LB0RA_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13082_10 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0LE0RD_1RF1LG_0RB0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0RE0LD_1LF1RG_0LB0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13082_11 : ~halts (TM_from_str "1RB---_1LC0RC_0LE1LD_0RB---_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE1RD_0LB---_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13082_12 : ~halts (TM_from_str "1RB---_1LC0RC_0LF1RD_0RE0LC_1LC0RF_1RA0LG_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13082_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_0LF1RB_1RG0LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13082_14 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_1LE0RA_1RF0LF_0RA0LG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
