(* SBC7_15761.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15761) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15761_00 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LA0RB_0RD1LE_0LF0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15761_01 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LA0RB_0RD1RD_0LG---_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15761_02 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LA0RB_0RD1RG_0LG---_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15761_03 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LA0RG_0LB1RB_0RD---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15761_04 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LA1LB_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15761_05 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LA1LG_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15761_06 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LA1LG_1RB0RF_0LD---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15761_07 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LE---_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15761_08 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15761_09 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15761_10 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15761_11 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15761_12 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_15761_13 : ~halts (TM_from_str "1RB1LD_0RC1RF_1RD1RB_1LE0RB_1LA0LE_0RG0LC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_15761_14 : ~halts (TM_from_str "1RB1LD_0RC1RF_1RD1RB_1LE0RB_1LA0LE_0RG0RC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
