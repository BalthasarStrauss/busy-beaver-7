(* SBC7_17899.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17899) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17899_00 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LD1RA_0LC1LE_---0LF_1RA1LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LB_1RD1LA_0RC1RE_---0RF_1LA1RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17899_01 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB0LF_0LF0RA_0RD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB0RF_0RF0LA_0LD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17899_02 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB0LG_0LF0RA_0LB1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB0RG_0RF0LA_0RB1RF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17899_03 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB0LG_0LF0RA_1LC1LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB0RG_0RF0LA_1RC1RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17899_04 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB1LE_0LF0RA_0RB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB1RE_0RF0LA_0LB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_17899_05 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB1LF_0LF0RA_1LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB1RF_0RF0LA_1RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D B [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17899_06 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB1LF_0RF0RA_1LC1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB1RF_0LF0LA_1RC1RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_17899_07 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB1LG_0LF0RA_0LG1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB1RG_0RF0LA_0RG1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D B [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17899_08 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB1LG_0LF0RA_1LC1LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB1RG_0RF0LA_1RC1RE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17899_09 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RF0LD_1LE1LB_1LC0LG_1LC0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LF0RD_1RE1RB_1RC0RG_1RC0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17899_10 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RF0LD_1LE1LF_1LC0LG_1LC0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LF0RD_1RE1RF_1RC0RG_1RC0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17899_11 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RF0LD_1LE1LF_1RD0LG_0RA0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LF0RD_1RE1RF_1LD0RG_0LA0RC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17899_12 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RF0LD_1LE1LG_0LC0LB_0RA0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LF0RD_1RE1RG_0RC0RB_0LA0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17899_13 : ~halts (TM_from_str "1RB0RC_1LC0RD_0LD1LD_1RA1LE_0LB0LF_1LG0LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_0RD1RD_1LA1RE_0RB0RF_1RG0RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17899_14 : ~halts (TM_from_str "1RB0RC_1LC0RD_0LE1RB_1LE0RA_1LF---_1LG0LE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_0RE1LB_1RE0LA_1RF---_1RG0RE_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.
