(* SBC7_18805.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18805) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18805_00 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RD0RB_1LE---_0RC0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18805_01 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RD0RB_1LE---_1RA0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18805_02 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RA0RD_1LE0LB_0LF---_0LB1LC_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011011 d1a=01 *)
Lemma sbc7_18805_03 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RE1LD_0LB0LG_0RF---_1RA---_0RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18805_04 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RF0LD_0RE0RG_1LB1RC_0RE0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18805_05 : ~halts (TM_from_str "1RB0RA_0LC1RC_0RA1RD_1LE---_0RC0LF_0LG1RE_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_18805_06 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LA1LD_0RE0LF_1RA1RA_0LC1LG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B A [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_18805_07 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LF1LD_0RE0LG_1RA1RF_1RB---_0LC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18805_08 : ~halts (TM_from_str "1RB0RA_0LC1RE_1RE1LD_0RE0LG_0RA1RF_1LD---_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18805_09 : ~halts (TM_from_str "1RB0RA_0LC1RF_0RE1RD_1LE1RC_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18805_10 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RE_0LE1RA_1RG0LF_0RC1LD_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18805_11 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RE_0LE1RA_1RG0LF_0RC1LD_0LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18805_12 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE0RF_1RB1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE0LF_1LB1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18805_13 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE0RF_1RB1LC_0LG0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE0LF_1LB1RC_0RG0RF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18805_14 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD1RB_0LE1RF_1RB1LC_0LE0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD1LB_0RE1LF_1LB1RC_0RE0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
