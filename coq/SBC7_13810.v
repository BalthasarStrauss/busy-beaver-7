(* SBC7_13810.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13810) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13810_00 : ~halts (TM_from_str "1RB0LE_0LC---_0RD0RB_1LE0RE_0LF1LC_1RC1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0LD0LB_1RE0LE_0RF1RC_1LC1RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13810_01 : ~halts (TM_from_str "1RB0LE_0LC---_0RD0RB_1LE0RF_1RA1RF_0RG0LF_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13810_02 : ~halts (TM_from_str "1RB0LE_0LC---_0RD1RC_1LB1RE_0RF1RG_1LG0RC_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13810_03 : ~halts (TM_from_str "1RB0LE_0LC---_0RD1RC_1LE1RC_1LF1LG_1RB1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0LD1LC_1RE1LC_1RF1RG_1LB1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13810_04 : ~halts (TM_from_str "1RB0LE_0LC---_0RF1LD_1RA0RC_1RC1LF_1LG0LE_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13810_05 : ~halts (TM_from_str "1RB0LE_0LC---_0RF1RD_1LA0RE_1RF1LG_1RD0RB_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13810_06 : ~halts (TM_from_str "1RB0LE_0LC---_0RG1LD_0LE0LC_1RF1LD_0RG0RC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13810_07 : ~halts (TM_from_str "1RB0LE_0LC---_0RG1LD_0LE0LC_1RF1RB_0RG0RC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13810_08 : ~halts (TM_from_str "1RB0LE_0LC---_0RG1LD_0LE0LC_1RF1RB_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13810_09 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1LB_1LF---_1RC0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1RB_1RF---_1LC0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13810_10 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1LB_1LF---_1RC0LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1RB_1RF---_1LC0RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13810_11 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1LB_1LF---_1RC0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1RB_1RF---_1LC0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13810_12 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1LB_1LF---_1RG0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1RB_1RF---_1LG0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13810_13 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1LB_1LF1LD_0RE0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1RB_1RF1RD_0LE0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13810_14 : ~halts (TM_from_str "1RB0LE_0LC---_1LE1RD_0RC1RD_1LF1RG_1RB1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RE1LD_0LC1LD_1RF1LG_1LB1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
