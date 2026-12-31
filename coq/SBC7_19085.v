(* SBC7_19085.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19085) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19085_00 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD1RE_0LE0RB_1RF1LD_0RC1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19085_01 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD1RG_0LE0RB_1RF1RC_0LA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19085_02 : ~halts (TM_from_str "1RB0RF_0RC0LC_1RD1LE_0LB---_1RA1LF_1LG1RA_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19085_03 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LD1LA_1LE1LD_1RA1LC_0RG0LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_0RD1RA_1RE1RD_1LA1RC_0LG0RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D A [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19085_04 : ~halts (TM_from_str "1RB0RF_0RC0LD_0RD0LA_1LE1LG_1LF0RA_1LB---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_0LD0RA_1RE1RG_1RF0LA_1RB---_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19085_05 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD0LA_1LE0RB_0LA0LF_1LG---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19085_06 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD0LA_1LE0RB_0LA0LF_1LG---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19085_07 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD0LA_1LE0RB_1LB0LF_1LG---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19085_08 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1RE_0LE1RB_1RF1LD_0RC1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19085_09 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LC_1LB1RE_1RF0LC_0RD1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19085_10 : ~halts (TM_from_str "1RB0RF_0RC0LF_1LD0RA_1LE---_1LG0RB_0LD1RB_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RF_1RD0LA_1RE---_1RG0LB_0RD1LB_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_19085_11 : ~halts (TM_from_str "1RB0RF_0RC0LF_1LD1LG_1LE0LA_1RA0LC_---1RA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RF_1RD1RG_1RE0RA_1LA0RC_---1LA_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G C [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19085_12 : ~halts (TM_from_str "1RB0RF_0RC0LF_1LD1RE_0LE---_1RF0LB_0RC1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19085_13 : ~halts (TM_from_str "1RB0RF_0RC0LF_1LD1RE_0LE0RA_1RB0LB_0RC1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19085_14 : ~halts (TM_from_str "1RB0RF_0RC0LF_1LD1RE_0LE0RA_1RF0LB_0RC0LG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
