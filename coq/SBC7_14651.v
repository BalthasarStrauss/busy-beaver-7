(* SBC7_14651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14651_00 : ~halts (TM_from_str "1RB0RC_1LC---_0RF0LD_1LE0LB_1RA0LA_1RG0RG_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LF0RD_1RE0RB_1LA0RA_1LG0LG_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14651_01 : ~halts (TM_from_str "1RB0RC_1LC---_0RF0LD_1LE1LD_1RF0LD_1LC0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14651_02 : ~halts (TM_from_str "1RB0RC_1LC---_0RF0LD_1LE1LD_1RF0LD_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14651_03 : ~halts (TM_from_str "1RB0RC_1LC---_0RF1RD_1LE1LD_1RF0LD_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14651_04 : ~halts (TM_from_str "1RB0RC_1LC---_1LD0RD_1LF0RE_1LF0LG_1RA0RG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1RD0LD_1RF0LE_1RF0RG_1LA0LG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14651_05 : ~halts (TM_from_str "1RB0RC_1LC---_1LE0LD_1LC1RF_0RD0RF_1LC1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14651_06 : ~halts (TM_from_str "1RB0RC_1LC---_1RA0RD_0RG0LE_1LF1LB_1LD1LF_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LA0LD_0LG0RE_1RF1RB_1RD1RF_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14651_07 : ~halts (TM_from_str "1RB0RC_1LC---_1RA1LD_0RE0LF_1RC1RF_0RG0LD_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14651_08 : ~halts (TM_from_str "1RB0RC_1LC---_1RA1LD_0RE1LG_1LF0LD_1RA0LE_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LA1RD_0LE1RG_1RF0RD_1LA0RE_1RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14651_09 : ~halts (TM_from_str "1RB0RC_1LC---_1RE0RD_0RE1RE_1LF1RA_1RD0LG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14651_10 : ~halts (TM_from_str "1RB0RC_1LC---_1RE0RD_1LG1RE_1LF1RA_1RE0LD_1RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14651_11 : ~halts (TM_from_str "1RB0RC_1LC---_1RE0RD_1RC1RE_1LF1RA_1RD0LG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14651_12 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_0LE0RC_0RC0LB_1LE1RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_0RE0LC_0LC0RB_1RE1LG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14651_13 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_0LE0RD_0RC0LB_1LE1RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_0RE0LD_0LC0RB_1RE1LG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14651_14 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_0LE1RG_0RC0LB_1LE1RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_0RE1LG_0LC0RB_1RE1LG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
