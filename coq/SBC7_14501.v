(* SBC7_14501.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14501) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14501_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LG0RD_0LE1LD_1RA1LF_0RF0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0110 d1a=- *)
Lemma sbc7_14501_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_0LB1LF_1RA0LB_1LG---_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14501_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LF_0LA0RG_1LG---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14501_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LB_0RF1RA_0LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14501_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LB_0RF1RG_0LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14501_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_0RF1RG_0LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14501_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF---_1RC1LG_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14501_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC1RF_0RF0LF_0LC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14501_08 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC1RF_0RF1RF_0LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14501_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1RA1LF_1RA1RG_0RE0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14501_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0LF_1RF0LD_1RG0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB0RF_1LF0RD_1LG0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14501_11 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0RD_1RF0LD_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB0LD_1LF0RD_0LG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14501_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB0RD_1RF0LD_1RG0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB0LD_1LF0RD_1LG0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14501_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB1LF_0RF0LD_1LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB1RF_0LF0RD_1RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14501_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0LB1RB_1RF0LD_1RG0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA1RD_0RB1LB_1LF0RD_1LG0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
