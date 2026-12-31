(* SBC7_12785.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12785) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12785_00 : ~halts (TM_from_str "1RB---_1LC0RD_1RG1RD_0RG1LE_0RE0LF_0LC1RE_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12785_01 : ~halts (TM_from_str "1RB---_1LC0RD_1RG1RD_0RG1LE_0RE0LF_1LC1RE_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12785_02 : ~halts (TM_from_str "1RB---_1LC0RE_0LA1LD_0RB1LF_0RB1LA_0LB0LG_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RA1RD_0LB1RF_0LB1RA_0RB0RG_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011001 d1=111001 d1a=1 *)
Lemma sbc7_12785_03 : ~halts (TM_from_str "1RB---_1LC0RE_0LB0LD_1RA0LF_0RB1RB_1LA1LG_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [1;0;1] [1] [0;1;1;0;0;1] [1;1;1;0;0;1] [1;0;1;1;0;1] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_12785_04 : ~halts (TM_from_str "1RB---_1LC0RE_0LG1LD_0RE0RE_1RG1RF_0RB0LG_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12785_05 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RB0LE_0RF1RG_0LB1LB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_1LB0RE_0LF1LG_0RB1RB_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12785_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RB0LG_1RB0RF_0RA0LF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LB0RG_1LB0LF_0LA0RF_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12785_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LF0RD_0RE0LE_1LC1RG_1RB0RD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12785_08 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1RD_0RF1LE_0RG0LC_1RG0LC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12785_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1RD_0RG1LB_0RF1LF_0LC0RA_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12785_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LD_0RE0RF_0RG0LB_1RB0LC_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12785_11 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LD_0RE1RG_0RF0LE_0LB0RA_0LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12785_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_1LC1LF_0LF1RA_0RC1RG_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12785_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE0LC_0RG0LB_0LF0RA_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12785_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE0LC_0RG0LB_0LG1RF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
