(* SBC7_20137.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20137) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20137_00 : ~halts (TM_from_str "1RB1RD_0RC---_1LB1LD_0RE0RA_1RA0RF_0LF1LG_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20137_01 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0LB_0RE0RA_1RA0RF_0LF1LG_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20137_02 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0LF_0RE0RA_1RA0RF_0LF1LG_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20137_03 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RC_0RE0RA_1RA0RF_0LF1LG_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20137_04 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RD_0LE0RF_0RF1LC_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LD_0RE0LF_0LF1RC_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20137_05 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RD_0LE0RF_1RB1LC_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LD_0RE0LF_1LB1RC_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20137_06 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RE_1RC0LG_1RF0LC_0LA0RB_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20137_07 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RE_1RC0LG_1RF0LC_0LA0RB_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20137_08 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RE_1RC0LG_1RF0LG_0LA0RB_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20137_09 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RE_1RC0LG_1RF0LG_0LA0RB_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20137_10 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RF_0LE0LG_0RF1LC_0LA0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LF_0RE0RG_0LF1RC_0RA0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20137_11 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RF_0LE0LG_1RB1LC_0LA0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LF_0RE0RG_1LB1RC_0RA0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_20137_12 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RF_0LE0LG_1RB1LC_0LE0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LF_0RE0RG_1LB1RC_0RE0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20137_13 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RF_0RE0RA_1RA0RF_0LF1LG_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_20137_14 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RG_0LE0LF_0RF1LC_0LA0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LG_0RE0RF_0LF1RC_0RA0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
