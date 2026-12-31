(* SBC7_14749.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14749) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14749_00 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD0RD_0LE1LB_1RG1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RF_1RD0LD_0RE1RB_1LG1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14749_01 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD1RA_1LE---_1RG0RB_0LA0RE_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14749_02 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD1RB_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RF_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14749_03 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD1RB_0LE1LE_0RA1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RF_1RD1LB_0RE1RE_0LA1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14749_04 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD1RE_0LE0LC_0RG1LA_---0LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14749_05 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LD1RA_0LE---_1RB0LF_0RC1RD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14749_06 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LD1RB_0LE1RF_0RA1LF_0LA---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RG_1RD1LB_0RE1LF_0LA1RF_0RA---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14749_07 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD0LD_0LE1RD_1RB1LF_1LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RG_1LD0RD_0RE1LD_1LB1RF_1RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14749_08 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD0LG_0LE1RD_1RB1LF_1LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RG_1LD0RG_0RE1LD_1LB1RF_1RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14749_09 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD1RA_1LC0LE_---1LF_0LA0LB_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14749_10 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD1RA_1LC0LE_---1LF_0LA0LB_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14749_11 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD1RA_1LC0LE_---1LF_0LA0LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14749_12 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD1RA_1LC0LE_---1LF_0LA0RB_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01110 d1=01111 d1a=- *)
Lemma sbc7_14749_13 : ~halts (TM_from_str "1RB0RD_0RC1RB_0RD0RA_1RE0LD_0LF1LG_0LB1LE_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [0] [0;1] [0] [0;1;1;1;0] [0;1;1;1;1] [0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=111 *)
Lemma sbc7_14749_14 : ~halts (TM_from_str "1RB0RD_0RC1RB_0RD0RA_1RE0LF_0RF---_1LG1RF_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1;1;1] [0;1;1] 15000%N. Qed.
