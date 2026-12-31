(* SBC7_18891.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18891) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18891_00 : ~halts (TM_from_str "1RB0RC_0LB1LC_0RD0RG_1LF1RE_1RC0LC_0LE0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_18891_01 : ~halts (TM_from_str "1RB0RC_0LB1RC_0RD0LA_1RE0LF_1LD0RA_0LG---_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1LC_0LD0RA_1LE0RF_1RD0LA_0RG---_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [1] [0] [1] [0;0;0;0] [0;0;1;0] [0;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18891_02 : ~halts (TM_from_str "1RB0RC_0LB1RC_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18891_03 : ~halts (TM_from_str "1RB0RC_0LC---_0LF0RD_0RE1LA_1LC1RF_1RD0LG_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18891_04 : ~halts (TM_from_str "1RB0RC_0LC---_0LF0RD_0RE1LA_1LC1RF_1RD0LG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18891_05 : ~halts (TM_from_str "1RB0RC_0LC---_0LF0RD_0RE1LA_1LC1RF_1RD0LG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18891_06 : ~halts (TM_from_str "1RB0RC_0LC---_0RD1RD_1LE0RG_1RD0LF_0LC1LB_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18891_07 : ~halts (TM_from_str "1RB0RC_0LC---_0RD1RD_1LE0RG_1RD0LF_0LC1LF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18891_08 : ~halts (TM_from_str "1RB0RC_0LC---_0RD1RD_1LE0RG_1RD0LF_1LE1LB_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18891_09 : ~halts (TM_from_str "1RB0RC_0LC---_0RE0LD_0RE1LF_1LF1RG_0LG0RA_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18891_10 : ~halts (TM_from_str "1RB0RC_0LC---_0RE0RD_0LE---_1LF1RG_0LG0RA_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18891_11 : ~halts (TM_from_str "1RB0RC_0LC---_0RF0LD_1LE1LD_1RF0LD_0RD0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18891_12 : ~halts (TM_from_str "1RB0RC_0LC---_0RF0LD_1RE1LD_0RF1LC_1LD1RG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18891_13 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1LD_0LE0RA_1RC0RG_1LD1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18891_14 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1RD_1LE1LB_1RF0LD_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
