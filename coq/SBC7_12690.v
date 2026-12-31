(* SBC7_12690.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12690) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12690_00 : ~halts (TM_from_str "1RB0LB_0LC0RF_0LA1RD_1RE0LD_0RF1RG_1LC---_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12690_01 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RE1LD_1LE0LG_0RA1LB_0LA0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1LE1RD_1RE0RG_0LA1RB_0RA0LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12690_02 : ~halts (TM_from_str "1RB0LB_0LC0RG_---1RD_1LE0RD_1RF0LD_0LD0RA_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12690_03 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RD1RC_1LE0RA_0LF---_1LC1LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10110 d1=10100 d1a=- *)
Lemma sbc7_12690_04 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RE0LD_1LC0RA_1RA1RF_1LA---_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1;0;0] [0] [1;0;1;1;0] [1;0;1;0;0] [0;1;1;0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_12690_05 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LD_1RE0RF_1LE0LF_1LD1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LD1RD_1LE0LF_1RE0RF_1RD1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D B [0] [1] [0;1] [1] [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12690_06 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RG0LD_1RE---_0LF1RE_1LE1LA_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LG0RD_1LE---_0RF1LE_1RE1RA_0LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12690_07 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RE1LD_0LE1LB_0RF1LG_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LE1RD_0RE1RB_0LF1RG_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12690_08 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF1LD_1LA1LF_0LC0RB_0RG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF1RD_1RA1RF_0RC0LB_0LG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12690_09 : ~halts (TM_from_str "1RB0LB_0LC1RB_1RE1LD_1LE0RF_0RA1LF_0LC1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LB_1LE1RD_1RE0LF_0LA1RF_0RC1LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12690_10 : ~halts (TM_from_str "1RB0LB_0LC1RB_1RE1LD_1LE0RF_0RA1LG_0RA1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LB_1LE1RD_1RE0LF_0LA1RG_0LA1LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12690_11 : ~halts (TM_from_str "1RB0LB_0LC1RD_1RE1RD_1LA---_1RF1RG_1RG0RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12690_12 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RG0LD_1LA---_0LF1LA_1LC0RB_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_0LG0RD_1RA---_0RF1RA_1RC0LB_0LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12690_13 : ~halts (TM_from_str "1RB0LB_0LC1RF_1LE1LD_1LB0RB_1RC0LG_0RD0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1RE1RD_1RB0LB_1LC0RG_0LD0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12690_14 : ~halts (TM_from_str "1RB0LB_0RC---_0LD1RF_1RE1RG_1LE0LF_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
