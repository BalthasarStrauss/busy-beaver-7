(* SBC7_13562.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13562) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13562_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0RC_1RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13562_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0RC_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13562_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0RC_1RG0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13562_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0RC_1RG0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13562_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RG0RF_1LD---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13562_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RG0RF_1LD---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13562_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RG0RF_1LG---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13562_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_1RF0RC_1RG1LE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13562_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1RC1RE_0RC1LF_0RG0LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_13562_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RG_0LF1RB_1LD0RD_0RA0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_13562_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RG_0LF1RB_1LD0RD_0RA0LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_13562_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LB_0LA1LD_---1RF_1LF0RG_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RB_0RA1RD_---1LF_1RF0LG_0RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13562_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LB_0LF0LE_0LA1LD_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RB_0RF0RE_0RA1RD_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13562_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LB1RB_0RE0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RB1LB_0LE0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_13562_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1RF_0LG1RB_0LF0RD_0RC---_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D F [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.
