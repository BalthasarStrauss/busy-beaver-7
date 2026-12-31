(* SBC7_12977.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12977) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12977_00 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_0RE1LD_0RF0LD_1RA0LF_1LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_12977_01 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RG_1RE1LE_1LF0LB_0LB0RD_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LG_1LE1RE_1RF0RB_0RB0LD_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=111 d1=011 d1a=- *)
Lemma sbc7_12977_02 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1RA_0RE1RB_1RF1RG_1LB0RB_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [0] [1] [1;1;1] [0;1;1] [0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12977_03 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1RG0LE_1LC0RA_0LD0LA_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_1LG0RE_1RC0LA_0RD0RA_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12977_04 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1RF0LE_1LC0RD_0LD0RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_1LF0RE_1RC0LD_0RD0LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12977_05 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_0LC0RD_0RG0RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_12977_06 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LE_1LD0RE_0RA1LF_0LG0RE_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F B E [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12977_07 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LG_0LF0LE_1LC1RA_1RA0RE_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RG_0RF0RE_1RC1LA_1LA0LE_1RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12977_08 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RG_0LG1RE_1LF0LG_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12977_09 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LG_1RF0LE_1LC0RD_1LD0RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RG_1LF0RE_1RC0LD_1RD0LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12977_10 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RE_0LA1LE_1RB1LF_0LC0LG_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LE_0RA1RE_1LB1RF_0RC0RG_1RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_12977_11 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RE_1RE0LE_0RF1LF_0LA0LG_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F E [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12977_12 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0LF0LE_1LG0LF_0RB0RA_0LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12977_13 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_1LG0LE_1LD0LF_0RB0RA_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12977_14 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0LD_0RE0LF_1LF1RG_0LC0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
