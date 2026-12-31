(* SBC7_12813.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12813) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12813_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF0RG_1LC1LE_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF0LG_1RC1RE_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12813_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF1LG_1LC0RE_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF1RG_1RC0LE_0RG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12813_02 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA1LB_0RF---_1LG0RG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA1RB_0LF---_1RG0LG_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12813_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA---_0LC0RG_1RG0LD_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_0RC0LG_1LG0RD_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12813_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RF0LD_1LA---_0RF1LF_1LG1LA_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LF0RD_1RA---_0LF1RF_1RG1RA_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12813_05 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LE---_1RF0LB_1LC1RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RE---_1LF0RB_1RC1LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12813_06 : ~halts (TM_from_str "1RB0LB_0LC0RF_0LA1RD_1RE0LB_0RF1RG_1LC---_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12813_07 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1RC_1LA1LE_1LD1LG_1RB1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1LC_1RA1RE_1RD1RG_1LB1LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12813_08 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LG0RD_1LE---_0LF0RA_1RA1RD_1RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12813_09 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RE1LD_1LE0RF_0RA1LB_0LA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1LE1RD_1RE0LF_0LA1RB_0RA1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12813_10 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RE1LD_1LE0RF_0RA1LG_0LA0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1LE1RD_1RE0LF_0LA1RG_0RA0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12813_11 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RE1LD_1LE0RF_0RA1LG_0LA0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1LE1RD_1RE0LF_0LA1RG_0RA0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12813_12 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RD1RD_0RE0RB_1LF1RA_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10110 d1=10100 d1a=- *)
Lemma sbc7_12813_13 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RE0LD_1LC0RA_1RA1RF_1LA---_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1;0;0] [0] [1;0;1;1;0] [1;0;1;0;0] [0;1;1;0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12813_14 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE0LD_1RC---_1LF1LB_1LA0RG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE0RD_1LC---_1RF1RB_1RA0LG_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
