(* SBC7_15654.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15654) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15654_00 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD---_1LE1RD_0LB1RG_0RD0LE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_15654_01 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RC_0LE1RG_1RF0LE_1LB1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1] [0] [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15654_02 : ~halts (TM_from_str "1RB1LC_1RC0LF_0RD0RG_1LE1RG_0LB---_0RD1RE_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15654_03 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0RC_0LE0RE_1RA1RF_1LB1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15654_04 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0RC_0LE0RG_0LB1RF_1LB1RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15654_05 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0RC_0LE0RG_1LB1RE_0RD0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15654_06 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0RC_1LE0RG_0LE0LF_1LB1RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_15654_07 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD1LG_0LE0RD_1RA1LF_1LA0LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RF_1LD1RG_0RE0LD_1LA1RF_1RA0RE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15654_08 : ~halts (TM_from_str "1RB1LC_1RC0LG_0LD1LE_0LB0RE_1RF0RA_1LB1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RG_0RD1RE_0RB0LE_1LF0LA_1RB1LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_15654_09 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD0RF_0LF0RE_---0RC_0LA1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RG_1RD0LF_0RF0LE_---0LC_0RA1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15654_10 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0LE_0LE0RG_1RF1LE_0LC1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15654_11 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0LE_0LE1RG_1RF1LE_0LC1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15654_12 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0LE_0RE0RG_1RF1LE_0LC1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15654_13 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0LE_0RE1RG_1RF1LE_0LC1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15654_14 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0LF_0LE0RE_0LF1RB_1RG1LF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
