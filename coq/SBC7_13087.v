(* SBC7_13087.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13087) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13087_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LD_1LE1LA_1RB0LG_0RB1LE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RD_1RE1RA_1LB0RG_0LB1RE_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13087_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0LD_0LC0RE_1RB0LG_0RG1LA_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0RD_0RC0LE_1LB0RG_0LG1RA_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13087_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1RD_1RF1LE_0LC0LD_0RE0LG_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13087_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LE_1LC0RG_1RC1RD_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13087_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE0RA_1LC0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE0LA_1RC0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13087_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_1LA0LG_0RG1RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_1RA0RG_0LG1LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13087_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_1LA0LG_1RB1RA_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_1RA0RG_1LB1LA_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13087_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_1LA0LG_1RB1RF_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_1RA0RG_1LB1LF_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13087_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1LD_1LE1LG_0LB0LD_0LG1LC_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB1RD_1RE1RG_0RB0RD_0RG1RC_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_13087_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RG1RA_0LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13087_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0RE0RG_0LB0RA_0RE0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_13087_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0RE1LF_0LB1RB_1RG0LB_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D F [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13087_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0RE1RG_0LB0RA_0RE0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13087_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0RE1RG_0LB0RA_0RE0LD_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13087_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0RE1RG_0LB0RA_0RE0LF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
