(* SBC7_12748.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12748) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12748_00 : ~halts (TM_from_str "1RB0LA_1RC0LC_0RD0LE_1LE1RD_0LB1RF_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12748_01 : ~halts (TM_from_str "1RB0LA_1RC0LE_0LD0RF_0RB1LD_0LF---_1RA0RG_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12748_02 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD1LE_1RG1LA_1RF1LE_0LF0RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12748_03 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LF_1LE1LD_1RB0LC_1RG0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RF_1RE1RD_1LB0RC_1LG0LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12748_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LD1LE_0RE1LA_1RF0RB_1RG0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12748_05 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RD1RD_0RE---_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12748_06 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RD1RD_0RE0RC_1LF1RG_0LA---_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12748_07 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RF1LA_0LE0RE_1RC1LF_1LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RD_0LF1RA_0RE0LE_1LC1RF_1RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12748_08 : ~halts (TM_from_str "1RB0LB_0LC0LG_0LF1RD_0RE1LG_1LC1LA_1RD1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_0RF1LD_0LE1RG_1RC1RA_1LD1RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12748_09 : ~halts (TM_from_str "1RB0LB_0LC0LG_0RG1RD_0RE---_1LF1RA_0LA---_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110100 d1=100100 d1a=- *)
Lemma sbc7_12748_10 : ~halts (TM_from_str "1RB0LB_0LC0LG_1LD0RD_1RE0RB_1RF1RA_0RB---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_1RD0LD_1LE0LB_1LF1LA_0LB---_1RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12748_11 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA1LE_0RF---_1LG0RG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA1RE_0LF---_1RG0LG_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12748_12 : ~halts (TM_from_str "1RB0LB_0LC0RC_0RD1RC_1LE1RF_0LF0RA_1RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12748_13 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LE0LD_1RA0RE_1RF0RG_1LA1RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12748_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_0RF0RG_1LG1LC_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_0LF0LG_1RG1RC_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
