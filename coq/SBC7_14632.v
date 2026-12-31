(* SBC7_14632.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14632) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14632_00 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD0LF_0LE1RG_1RB1LC_0RA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD0RF_0RE1LG_1LB1RC_0LA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14632_01 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD0LF_0LE1RG_1RB1LC_0RA0LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD0RF_0RE1LG_1LB1RC_0LA0RD_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14632_02 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD0LF_0LE1RG_1RB1LC_0RE---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD0RF_0RE1LG_1LB1RC_0LE---_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14632_03 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD0LF_0LE1RG_1RB1LC_0RE0LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD0RF_0RE1LG_1LB1RC_0LE0RD_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_14632_04 : ~halts (TM_from_str "1RB0RC_0RC1LA_1LD1RG_0LE---_0LA1LF_1LA0LD_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_1RD1LG_0RE---_0RA1RF_1RA0RD_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14632_05 : ~halts (TM_from_str "1RB0RC_0RC1LD_1LA1RE_---0LE_0RG0LF_1RG1LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14632_06 : ~halts (TM_from_str "1RB0RC_0RC1LD_1LD1RE_0LE0RF_1RB0LB_0RA0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14632_07 : ~halts (TM_from_str "1RB0RC_0RC1LD_1LD1RE_0LE1RA_1RF0LB_0RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14632_08 : ~halts (TM_from_str "1RB0RC_0RC1LD_1RD1LC_0LE0RA_1LB0LF_1LG---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RD_1LD1RC_0RE0LA_1RB0RF_1RG---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14632_09 : ~halts (TM_from_str "1RB0RC_0RC1LE_0RD0LG_1LA1RF_---0LF_1RC1RG_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14632_10 : ~halts (TM_from_str "1RB0RC_0RC1LE_1LD1RE_0RB---_0RF0RD_1LG0LF_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14632_11 : ~halts (TM_from_str "1RB0RC_0RC1LE_1LD1RE_0RB0RD_0RF---_1LG0LF_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14632_12 : ~halts (TM_from_str "1RB0RC_0RC1LF_0LD1RF_1LE0LB_0LA1LB_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14632_13 : ~halts (TM_from_str "1RB0RC_0RC1LF_1LD0RD_0LE1LB_1RB1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RF_1RD0LD_0RE1RB_1LB1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14632_14 : ~halts (TM_from_str "1RB0RC_0RC1LF_1LD0RD_0LE1LG_1RF0LD_0RG---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RF_1RD0LD_0RE1RG_1LF0RD_0LG---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.
