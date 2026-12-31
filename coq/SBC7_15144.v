(* SBC7_15144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15144_00 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD1RA_1RE1LC_0RF1LD_0LC1LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15144_01 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD1RA_1RE1LC_0RF1LD_0LC1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B A [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_15144_02 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB0LD_1LE1RA_0LF0LC_1LG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_15144_03 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB0LD_1LE1RA_1RB0LC_1LG0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_15144_04 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB0LD_1LE1RA_1RB0LC_1LG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_15144_05 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB0LD_1LE1RE_1RB0LC_1LG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15144_06 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LF_1LE---_1LA0LA_1RA1LD_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15144_07 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE---_0RG0LF_0RC0LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15144_08 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE---_1LA0LF_0RC1RD_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15144_09 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE---_1RB0LF_0RC0LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15144_10 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE---_1RG0LF_0RC0LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15144_11 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE0RA_1RB0LF_0RC1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15144_12 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE1LB_1LB1LD_0RC1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15144_13 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE1LB_1RF1LD_0RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15144_14 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE1LF_1LB1LD_0RC1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
