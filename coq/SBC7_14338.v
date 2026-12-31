(* SBC7_14338.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14338) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14338_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RA_0RF1LD_0LG0RB_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14338_01 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RA_0RF1LD_0LG0RB_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14338_02 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RA_0RF1RF_0LG0RB_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14338_03 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RA_1RF0LF_0RC1LD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14338_04 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE1RG_0RF1LD_0LA0RB_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_14338_05 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_0LE0RA_1RB1LC_0RG1RC_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_0RE0LA_1LB1RC_0LG1LC_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_14338_06 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_0LE0RA_1RB1LC_0RG1RC_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_0RE0LA_1LB1RC_0LG1LC_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14338_07 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_0LE1LF_0LA1RC_1RG0RB_0LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [0;1] [1] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14338_08 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE0RB_0RF1RF_0RD0LA_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14338_09 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE0RB_0RF1RF_0RD0LA_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14338_10 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE0RB_0RF1RF_0RD0LA_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14338_11 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1RE0RB_0LF1LF_0RD0LA_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14338_12 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RG_1LE0RB_1RA1RF_0RC0LF_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14338_13 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RG_1LE0RB_1RA1RF_0RC0LF_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14338_14 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RG_1LE0RF_1RA1RF_0RC0LF_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
