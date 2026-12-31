(* SBC7_13143.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13143) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13143_00 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LC1RF_0LB0RA_0RG---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13143_01 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LC1RF_0LD0RA_1LD0RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13143_02 : ~halts (TM_from_str "1RB---_1LC0LD_1RF0LD_0RE1RF_0LB0RA_0RG0RA_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13143_03 : ~halts (TM_from_str "1RB---_1LC0LD_1RG0LD_0LE1RE_0RF1RA_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13143_04 : ~halts (TM_from_str "1RB---_1LC0LD_1RG0LD_0LE1RE_0RF1RB_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13143_05 : ~halts (TM_from_str "1RB---_1LC0LE_0LE0LD_1LC0RA_0RF1RE_1RG0LB_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13143_06 : ~halts (TM_from_str "1RB---_1LC0LE_0RD1LC_0RG0LE_1LF1RC_1RG0LE_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13143_07 : ~halts (TM_from_str "1RB---_1LC0LE_0RG1RD_0RB1LB_1RF1RD_0LG0RA_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13143_08 : ~halts (TM_from_str "1RB---_1LC0LE_1RF1LD_1LA0LB_0LC1LC_1LE0RG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LF1RD_1RA0RB_0RC1RC_1RE0LG_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13143_09 : ~halts (TM_from_str "1RB---_1LC0LE_1RF1RD_0RG1LB_0RF1RD_0LB0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13143_10 : ~halts (TM_from_str "1RB---_1LC0LE_1RF1RD_0RG1LB_1LC1RD_0LE0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13143_11 : ~halts (TM_from_str "1RB---_1LC0LE_1RG1LD_0RE0RC_0LC0LF_1LB0RD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LG1RD_0LE0LC_0RC0RF_1RB0LD_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13143_12 : ~halts (TM_from_str "1RB---_1LC0LF_---0LD_1RE1LG_1RB0LF_0LD0RD_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_---0RD_1LE1RG_1LB0RF_0RD0LD_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13143_13 : ~halts (TM_from_str "1RB---_1LC0LF_0LC0LD_1RE1LG_1RB0LF_1RC0RD_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RC0RD_1LE1RG_1LB0RF_1LC0LD_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13143_14 : ~halts (TM_from_str "1RB---_1LC0LF_0LE0RD_1RB1LC_1RA0LD_1RG0RF_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
