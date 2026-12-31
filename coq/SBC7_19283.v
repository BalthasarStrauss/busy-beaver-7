(* SBC7_19283.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19283) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19283_00 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD---_0RE0RA_0LF0LF_0LA1RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19283_01 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD---_---1LE_1LA1RF_0RA1LF_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19283_02 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD---_1RC1LE_1LA1RF_0RA1LF_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19283_03 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD1LC_1RD1RE_1RF0RA_1LF0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19283_04 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD---_1LF0LE_1RG1LF_1LA0LD_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19283_05 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0LA_0LE1LD_1RF0LC_1LC---_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0RA_0RE1RD_1LF0RC_1RC---_1LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat B E D [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19283_06 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RA_0LF0LE_0RC0LC_1LE0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19283_07 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1LF_0LA1LB_1RF0RC_0RA0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19283_08 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0RB_1LC1RA_1LF0LA_1LC0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19283_09 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD---_0LB1LE_1LA0LC_0RA0RB_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19283_10 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD---_0LB1LE_1LA0LC_0RA0RB_0LC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19283_11 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD---_0RD1LE_1LA0LC_0RA0RB_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19283_12 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD---_0RD1LE_1LA0LC_0RA0RB_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19283_13 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0LE_1LF1LE_0RA0LC_1RG---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19283_14 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LC0LD_0LE1LD_1RA1RB_1RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
