(* SBC7_12945.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12945) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12945_00 : ~halts (TM_from_str "1RB---_0LC0RE_0RF0LD_0RE1RB_1LB1RG_1LA0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12945_01 : ~halts (TM_from_str "1RB---_0LC0RE_0RG0LD_1LE1RF_0LF1LC_0RB0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12945_02 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LD_1RE0LC_1RF0RA_1LG0RG_1LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_12945_03 : ~halts (TM_from_str "1RB---_0LC0RE_1RC1LD_1RB0LE_1LF0RG_1LD0LA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1LC1RD_1LB0RE_1RF0LG_1RD0RA_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12945_04 : ~halts (TM_from_str "1RB---_0LC0RF_0LB1LD_1RE0LF_1LG1RC_0LG0RA_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RB1RD_1LE0RF_1RG1LC_0RG0LA_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12945_05 : ~halts (TM_from_str "1RB---_0LC0RF_0LB1LD_1RE0LF_1LG1RC_0LG0RD_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RB1RD_1LE0RF_1RG1LC_0RG0LD_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12945_06 : ~halts (TM_from_str "1RB---_0LC0RF_0LD0RD_0RE1LF_1LA0LB_1LG0RG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RD0LD_0LE1RF_1RA0RB_1RG0LG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_12945_07 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0RD_0RE1LB_1LF1RG_0RD0RE_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [1] [0;0;1] [1] [0;0;0;1;1;1] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12945_08 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0RD_1LE0LB_1LA0RC_1LC0RE_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RG0LD_1RE0RB_1RA0LC_1RC0LE_0LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12945_09 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RE0LC_0LE1RA_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12945_10 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RE0LC_0RB1RA_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1011 d1a=101 *)
Lemma sbc7_12945_11 : ~halts (TM_from_str "1RB---_0LC0RF_1RD0RC_1LE0LB_1LA0LD_0RG1RG_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12945_12 : ~halts (TM_from_str "1RB---_0LC0RF_1RD1LC_1LA0LE_0RA0LF_1RG0RD_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12945_13 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0RD_0LE0LA_1LB1RG_0RE1LC_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12945_14 : ~halts (TM_from_str "1RB---_0LC0RG_0LD1LC_1RD1RE_0RF0RB_1RG0LA_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
