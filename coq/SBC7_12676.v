(* SBC7_12676.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12676) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12676_00 : ~halts (TM_from_str "1RB---_1LC1RF_1RF0LD_1LE0RG_1RB1LG_0RE0RA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LF0RD_1RE0LG_1LB1RG_0LE0LA_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12676_01 : ~halts (TM_from_str "1RB---_1LC1RF_1RG0LD_1RE0RF_0LF0RC_1LD0RG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12676_02 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1RE0LG_0LF0RA_0RA1RF_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12676_03 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1RD_1RE0LE_0RB1RF_0LD0RE_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12676_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB0LB_1RF1RB_0RB---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12676_05 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0LD1RB_1RD1LC_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12676_06 : ~halts (TM_from_str "1RB---_1LC1RG_0RB1LD_1LE0RC_1RF0LC_0RA0RE_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12676_07 : ~halts (TM_from_str "1RB---_1LC1RG_0RB1LD_1LE0RC_1RF0LC_1RA0RE_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12676_08 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_0LC1RB_1RF1RB_1RB0RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_12676_09 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_0LC1RB_1RF1RD_1RD0RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12676_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_0RB1LF_0RB1LF_0LC0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12676_11 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_1RB1RG_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12676_12 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12676_13 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LE_1LE1RF_0LB1RF_0RG1RA_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12676_14 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RE_1LE1RF_0LB0RC_0RE1LG_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
