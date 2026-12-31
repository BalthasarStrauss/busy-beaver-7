(* SBC7_15140.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15140) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15140_00 : ~halts (TM_from_str "1RB0RG_0RC0RB_0LD1RA_0RE1RB_1LF0LC_0LA0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15140_01 : ~halts (TM_from_str "1RB0RG_0RC0RB_0RD0LB_1LE1RA_1LF1RF_0LA0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15140_02 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE---_0RG0LF_0RC0LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15140_03 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE---_1LA0LF_0RC1RD_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15140_04 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE---_1RF0LF_0RC0LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15140_05 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE---_1RG0LF_0RC0LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15140_06 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE0LA_0LF0RD_1RC0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15140_07 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE0RA_1RF0LF_0RC1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15140_08 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE1RC_1RD0LF_1LE0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15140_09 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE1RC_1RD0LF_1LE0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15140_10 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0RE0LD_1RF1LF_0LA0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15140_11 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0RE0LD_1RF1LF_0LA0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15140_12 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0RE0LD_1RF1LF_1RE0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110001 d1=110010 d1a=- *)
Lemma sbc7_15140_13 : ~halts (TM_from_str "1RB0RG_0RC0RB_1RD---_0LE1RG_1LF1RE_1LA0LD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [0] [0] [0;1;0] [0] [1;1;0;0;0;1] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15140_14 : ~halts (TM_from_str "1RB0RG_0RC0RC_0LD---_0LE1RA_1RG0LF_1LE1RF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
