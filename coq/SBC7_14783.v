(* SBC7_14783.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14783) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14783_00 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD1LC_1RF0LE_0RF0LC_1RB---_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14783_01 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE0LD_1LC1RB_---1RF_1RB0RC_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14783_02 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE0LD_1LC1RB_---1RF_1RB0RC_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14783_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE0LD_1LC1RB_---1RF_1RB0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14783_04 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE0LD_1LC1RB_---1RF_1RB0RC_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14783_05 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE0RA_0RB0RE_0LB1LF_---0LG_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14783_06 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE1LD_1LE0LB_1LF0RF_0RA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_1LE1RD_1RE0RB_1RF0LF_0LA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14783_07 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RF0LD_1LE1RB_1RE1RC_---1LD_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14783_08 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RF0LD_1LE1RB_1RE1RC_---1LD_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14783_09 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RF0LD_1LE1RB_1RE1RC_---1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14783_10 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RF0LD_1LE1RB_1RE1RC_---1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14783_11 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RF0LD_1LE1RB_1RE1RC_---1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14783_12 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RF1LD_0LE0RD_1LB0LE_0RA0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_1LF1RD_0RE0LD_1RB0RE_0LA0LF_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14783_13 : ~halts (TM_from_str "1RB0RD_1RC---_0LD1RA_1RF0LE_0RG1LC_0RG0RC_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E D C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14783_14 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RG_1RE0LF_1RF0RG_1LD1LC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
