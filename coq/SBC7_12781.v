(* SBC7_12781.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12781) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12781_00 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1RD_0RG1LB_0LF0RA_1RE1LC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12781_01 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1RD_0RG1LB_1LF0RA_0RG0RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12781_02 : ~halts (TM_from_str "1RB---_1LC0LD_0RE0LD_1RE1RG_0LF0RA_1RE1LD_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12781_03 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_0LG0RE_1RF1RA_1RD1RC_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12781_04 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_0RE1RF_0LB0RA_0RG---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12781_05 : ~halts (TM_from_str "1RB---_1LC0LD_1RF1LA_0RE0LE_0RB1LG_1LD0RG_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1LF1RA_0LE0RE_0LB1RG_1RD0LG_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12781_06 : ~halts (TM_from_str "1RB---_1LC0LD_1RG0LD_0LE1RE_0RF1RB_0RG0LB_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12781_07 : ~halts (TM_from_str "1RB---_1LC0LD_1RG0LD_0LE1RE_0RF1RB_0RG0LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12781_08 : ~halts (TM_from_str "1RB---_1LC0LD_1RG0LD_0LE1RE_0RF1RF_0RG0LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12781_09 : ~halts (TM_from_str "1RB---_1LC0LE_0LD0RC_1RE1LF_0RF0LD_0LG0LA_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0RD0LC_1LE1RF_0LF0RD_0RG0RA_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12781_10 : ~halts (TM_from_str "1RB---_1LC0LE_0RD1LC_0RG0LE_1LF1RC_1RG0LE_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12781_11 : ~halts (TM_from_str "1RB---_1LC0LE_0RF1LD_1LE1LG_0LC1RC_1RE1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LF1RD_1RE1RG_0RC1LC_1LE1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12781_12 : ~halts (TM_from_str "1RB---_1LC0LE_1RF1LD_1LA0LB_1LB1LC_1LE0RG_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LF1RD_1RA0RB_1RB1RC_1RE0LG_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12781_13 : ~halts (TM_from_str "1RB---_1LC0LF_0RG0LD_1RE0LE_1RB1LG_1RC0RF_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12781_14 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LD_1RE0LG_1RB0RA_0RD0RC_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
