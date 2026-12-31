(* SBC7_16938.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16938) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16938_00 : ~halts (TM_from_str "1RB1RE_0LC1RC_1LA1LD_1LB1LF_1LC0RA_0LC1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LC_1RA1RD_1RB1RF_1RC0LA_0RC1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16938_01 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RA1LD_0LB1LC_0RF0RA_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16938_02 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RE1RD_1LA0RE_0RF0LE_1LB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16938_03 : ~halts (TM_from_str "1RB1RE_0LC1RD_1LA1LB_0RA1LF_0RF0RG_1RA0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F A [0] [0] [1;0] [0] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16938_04 : ~halts (TM_from_str "1RB1RE_0LC1RE_0LD1LC_1RA0LC_1RF0RF_1LG0RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16938_05 : ~halts (TM_from_str "1RB1RE_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RA0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16938_06 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RD1LB_0RA---_1RF0RG_1RC1LE_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16938_07 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RD1RC_1LE---_0RG0LF_0RA1LG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16938_08 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RD1RC_1LE---_0RG0LF_1LE1LG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16938_09 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RF0LD_1LA1LC_0RF1RG_1RG1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16938_10 : ~halts (TM_from_str "1RB1RE_0LC1RF_---0LD_1LE0RA_1LA0LB_1LC0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LF_---0RD_1RE0LA_1RA0RB_1RC0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16938_11 : ~halts (TM_from_str "1RB1RE_0LC1RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16938_12 : ~halts (TM_from_str "1RB1RE_0LC1RF_1LD1RC_1RA0LC_1RF---_0RD0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16938_13 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RA0LD_1LC1RD_1RF---_0RC0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16938_14 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RA1LD_0LB1LC_0RG0RA_0RD---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
