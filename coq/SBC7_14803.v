(* SBC7_14803.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14803) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14803_00 : ~halts (TM_from_str "1RB0RE_0LC---_1LE1RD_1LE1RG_1LF0LC_0RC0RD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14803_01 : ~halts (TM_from_str "1RB0RE_0LC---_1LF0RD_0RE0LD_1LC1RG_1RA1RD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14803_02 : ~halts (TM_from_str "1RB0RE_0LC---_1LF0RD_0RE0RB_1LF1RG_0LG1RA_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14803_03 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LE_0RC0RB_0RG0RA_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14803_04 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LE_0RC1RG_0LD0RA_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14803_05 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LG_0RC0RB_0LD0RA_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14803_06 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0LG_0RC0RB_0LD0RA_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14803_07 : ~halts (TM_from_str "1RB0RE_0LC---_1LF1RD_1RE0RF_0RC0RB_0LG0RA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14803_08 : ~halts (TM_from_str "1RB0RE_0LC---_1LG0LD_0LE0RF_1RF0RB_0RG0LA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RG0RD_0RE0LF_1LF0LB_0LG0RA_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14803_09 : ~halts (TM_from_str "1RB0RE_0LC---_1RA0LD_1LC0LG_1RF0RE_1RC0RD_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14803_10 : ~halts (TM_from_str "1RB0RE_0LC---_1RA0LD_1LC1LG_1RF0LF_1RG1RF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14803_11 : ~halts (TM_from_str "1RB0RE_0LC---_1RA0LD_1RE0LD_1RF0LG_1LE0RC_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14803_12 : ~halts (TM_from_str "1RB0RE_0LC---_1RA0LD_1RE1RB_1RF0LG_1LE0RC_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14803_13 : ~halts (TM_from_str "1RB0RE_0LC---_1RA1LD_0RE1RG_1RF0LF_1LC0RG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14803_14 : ~halts (TM_from_str "1RB0RE_0LC---_1RA1RD_0RE0LD_1LF1RG_1LC0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
