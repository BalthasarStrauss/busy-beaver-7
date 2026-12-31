(* SBC7_19519.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19519) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19519_00 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LD0LB_1LE0RG_0LF1LB_1RC---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_0RD0RB_1RE0LG_0RF1RB_1LC---_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19519_01 : ~halts (TM_from_str "1RB1LC_1LC0LD_0LD0RD_1LF1RE_0LB0RG_1RE1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RD_0RD0LD_1RF1LE_0RB0LG_1LE1RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19519_02 : ~halts (TM_from_str "1RB1LC_1LC0LD_0RB1LB_1LA1LE_1RF---_1RC0RG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RD_0LB1RB_1RA1RE_1LF---_1LC0LG_1LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19519_03 : ~halts (TM_from_str "1RB1LC_1LC0LD_0RB1LB_1LA1LE_1RF0LG_1RC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RD_0LB1RB_1RA1RE_1LF0RG_1LC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19519_04 : ~halts (TM_from_str "1RB1LC_1LC0LD_1RE0LD_1LC1RF_0RD0RA_1RG---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_19519_05 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0LB_0RA0RF_1LA1RF_1RG---_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RE_0RD0RB_0LA0LF_1RA1LF_1LG---_1RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D C B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19519_06 : ~halts (TM_from_str "1RB1LC_1LC0LF_0LD0LD_1RE0LA_1RB1LF_---0RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19519_07 : ~halts (TM_from_str "1RB1LC_1LC0LF_0LD0RA_1RE0LA_1RB1LF_---0RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19519_08 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RD0LC_1LE1LA_1LF0LG_0LB0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LD0RC_1RE1RA_1RF0RG_0RB0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19519_09 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RD0LC_1LE1LA_1LF1LG_0LB0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LD0RC_1RE1RA_1RF1RG_0RB0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19519_10 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RD0LD_1LE1LA_1LB0LF_0LG0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LD0RD_1RE1RA_1RB0RF_0RG0LE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19519_11 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RD1LD_1LE1LA_0LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LD1RD_1RE1RA_0RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19519_12 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF0LD_1LE0LG_1LB0LG_---1LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF0RD_1RE0RG_1RB0RG_---1RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19519_13 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF0LD_1LE1LA_1LB0LG_---1LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF0RD_1RE1RA_1RB0RG_---1RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19519_14 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF0LD_1LE1LF_1LB0LG_---1LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LF0RD_1RE1RF_1RB0RG_---1RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
