(* SBC7_14106.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14106) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14106_00 : ~halts (TM_from_str "1RB0LF_0LC---_0RG1RD_1LE0LC_1RA0LD_1RE1RC_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14106_01 : ~halts (TM_from_str "1RB0LF_0LC---_0RG1RD_1LE0LC_1RA0LD_1RE1RC_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14106_02 : ~halts (TM_from_str "1RB0LF_0LC---_1LC1LD_0LE0LA_1LF0RE_0RG1RB_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1RC1RD_0RE0RA_1RF0LE_0LG1LB_0LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14106_03 : ~halts (TM_from_str "1RB0LF_0LC---_1LC1LD_1LE0LA_1LF0RG_0RE1RB_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1RC1RD_1RE0RA_1RF0LG_0LE1LB_0LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14106_04 : ~halts (TM_from_str "1RB0LF_0LC---_1LD1RD_1LE0LE_0LA0RF_0RB1RG_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1RD1LD_1RE0RE_0RA0LF_0LB1LG_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14106_05 : ~halts (TM_from_str "1RB0LF_0LC---_1LE0LD_1LC1LC_1RF0RD_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14106_06 : ~halts (TM_from_str "1RB0LF_0LC---_1LF0LD_0LE1LC_1RA1RG_1RE0RD_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14106_07 : ~halts (TM_from_str "1RB0LF_0LC---_1LF0RD_0RE0LD_1LC1RG_1RA1RD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14106_08 : ~halts (TM_from_str "1RB0LF_0LC---_1RB0RD_1RE0RG_1LF1RC_1RG1LF_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14106_09 : ~halts (TM_from_str "1RB0LF_0LC---_1RC0RD_1RE0LG_1LA0RG_1LD0RF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1LC0LD_1LE0RG_1RA0LG_1RD0LF_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14106_10 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0LD_1LC1LF_1RF1RE_0RA1RG_1LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14106_11 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0LD_1LC1RD_1RF0RB_0RA0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14106_12 : ~halts (TM_from_str "1RB0LF_0LC---_1RE0LD_1LC1RD_1RG0RF_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14106_13 : ~halts (TM_from_str "1RB0LF_0LC---_1RF1LD_1LE0RG_0LC1RA_0RD0LB_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1LF1RD_1RE0LG_0RC1LA_0LD0RB_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14106_14 : ~halts (TM_from_str "1RB0LF_0LC---_1RG1LD_1LE0LC_1RE1RF_0RA0RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
