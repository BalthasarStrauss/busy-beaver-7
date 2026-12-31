(* SBC7_19360.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19360) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19360_00 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_1LB---_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19360_01 : ~halts (TM_from_str "1RB1LB_0LC1RE_0RA1LD_1LA0LF_---0RF_1RG1LB_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LE_0LA1RD_1RA0RF_---0LF_1LG1RB_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19360_02 : ~halts (TM_from_str "1RB1LB_0LC1RF_0LA0RD_1RE---_0RB0RG_0LF1LA_1LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LF_0RA0LD_1LE---_0LB0LG_0RF1RA_1RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19360_03 : ~halts (TM_from_str "1RB1LB_0LC1RF_0RA1LD_0LE0RB_0LF0RG_1RD0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19360_04 : ~halts (TM_from_str "1RB1LB_0LC1RF_0RA1LD_0LE0RB_0LF0RG_1RD0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19360_05 : ~halts (TM_from_str "1RB1LB_0LC1RF_0RA1LD_0LE0RB_0LF1RE_1RD0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19360_06 : ~halts (TM_from_str "1RB1LB_0LC1RF_1RA1LD_1LE0LG_1LF1LD_1LC0RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LF_1LA1RD_1RE0RG_1RF1RD_1RC0LB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19360_07 : ~halts (TM_from_str "1RB1LB_0LC1RF_1RD1LB_0RE0LG_1LB1RC_0RD0LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19360_08 : ~halts (TM_from_str "1RB1LB_0LC1RF_1RF1LD_1LE0RB_0RA0LF_0RD1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LF_1LF1RD_1RE0LB_0LA0RF_0LD1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19360_09 : ~halts (TM_from_str "1RB1LB_0RC---_0LD0LD_1LE1RG_1RF1LC_1RD0RF_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19360_10 : ~halts (TM_from_str "1RB1LB_0RC---_0RD0LD_0LE1RF_1RF1LG_0RG0LA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0LD0RD_0RE1LF_1LF1RG_0LG0RA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19360_11 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0RD_0LE1RG_1RF1LC_0RC0LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0LD_0RE1LG_1LF1RC_0LC0RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19360_12 : ~halts (TM_from_str "1RB1LB_0RC---_1LD1RC_0LA0LE_1LF1RB_1LB0LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD1LC_0RA0RE_1RF1LB_1RB0RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19360_13 : ~halts (TM_from_str "1RB1LB_0RC---_1LD1RC_0LA0LE_1LF1RB_1RC0LG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD1LC_0RA0RE_1RF1LB_1LC0RG_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19360_14 : ~halts (TM_from_str "1RB1LB_0RC---_1RD0LF_0RE0LA_1LF0RF_0LG0LB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1LD0RF_0LE0RA_1RF0LF_0RG0RB_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
