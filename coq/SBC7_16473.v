(* SBC7_16473.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16473) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16473_00 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LA_1LE0RE_0LB1RC_1RF0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RA_1RE0LE_0RB1LC_1LF0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16473_01 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1LG_1LE0RF_0LB0LC_0LB1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD1RG_1RE0LF_0RB0RC_0RB1LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16473_02 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1RA_1LE0RE_0LB1RC_0LB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD1LA_1RE0LE_0RB1LC_0RB0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16473_03 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LB0RE_0LA1RE_0RG1RA_1RG1LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_16473_04 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0LF_1RE1LG_0LA0RE_1LB0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_1LD0RF_1LE1RG_0RA0LE_1RB0RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16473_05 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD1RE_0LC0LA_0RF0RG_1LA0RC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [1] [0] [0;1;1;1] [0;1;0;1] [1;1;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16473_06 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD---_1LE1RF_1RA1LC_0RG0LB_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16473_07 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD---_1LE1RF_1RA1RF_0RG0LB_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16473_08 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD---_1LE1RG_0RA1LC_0LB0RC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16473_09 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD---_1LE1RG_0RA1LC_0LB0RC_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16473_10 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD---_1LE1RG_1RA1RF_0RG0LB_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16473_11 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD0RG_0LA0RB_1RA---_1RD0LF_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16473_12 : ~halts (TM_from_str "1RB1LF_1RC1LF_0LD0LG_0LA0RE_1LD0LC_1LE1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RF_0RD0RG_0RA0LE_1RD0RC_1RE1LC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16473_13 : ~halts (TM_from_str "1RB1LF_1RC1LF_0LD0RA_0LF0RE_0RD---_0LG0RF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RF_0RD0LA_0RF0LE_0LD---_0RG0LF_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16473_14 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
