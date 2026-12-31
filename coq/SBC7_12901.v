(* SBC7_12901.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12901) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12901_00 : ~halts (TM_from_str "1RB---_1LC0LF_0LA0RD_0RE1RD_1LE1LB_1LB1LG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RA0LD_0LE1LD_1RE1RB_1RB1RG_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12901_01 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LC_0LE0RA_1LF1LF_1RD1RG_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12901_02 : ~halts (TM_from_str "1RB---_1LC0LF_0RE0LD_1RE1LF_0LD0RA_1RE1RG_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12901_03 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_0LA1RF_1RG1LB_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_0RA1LF_1LG1RB_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12901_04 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1RC0RD_1LG1LA_0LG1LB_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1LC0LD_1RG1RA_0RG1RB_1LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12901_05 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LC1RF_0LD0RA_0RG1RE_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12901_06 : ~halts (TM_from_str "1RB---_1LC0LF_1RG0LD_1LE0RA_0LF0LD_0RC1RF_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12901_07 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0RC_1RE1LF_0RB1LA_0LE0LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RD0LC_1LE1RF_0LB1RA_0RE0RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12901_08 : ~halts (TM_from_str "1RB---_1LC0LG_0LE0LD_1LB0RF_1LF0RA_1RC---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RE0RD_1RB0LF_1RF0LA_1LC---_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12901_09 : ~halts (TM_from_str "1RB---_1LC0LG_0RF0LD_1LE1RG_1RF0LD_0LD0RA_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12901_10 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_0LE0RC_0RC1LA_1LE1RG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LF0RD_0RE0LC_0LC1RA_1RE1LG_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12901_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_1RE1LB_0LD0RC_1RA0RE_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LF0RD_1LE1RB_0RD0LC_1LA0LE_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12901_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0RE1RB_0RF0LB_1LD0RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_12901_13 : ~halts (TM_from_str "1RB---_1LC0RA_1RG0LD_1LE0RE_0LF1RG_0RC0LC_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12901_14 : ~halts (TM_from_str "1RB---_1LC0RC_0LB1LD_0RE1LG_1LA1RF_0RE0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RB1RD_0LE1RG_1RA1LF_0LE0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
