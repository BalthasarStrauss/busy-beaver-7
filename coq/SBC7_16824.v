(* SBC7_16824.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16824) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16824_00 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RG_0LE---_1LF1LF_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16824_01 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RG_0LE---_1LF1LF_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16824_02 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RG_0LE---_1RB1LF_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16824_03 : ~halts (TM_from_str "1RB1RD_0RC0LC_1RD0LA_1LE0RE_0RF1LA_1LA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16824_04 : ~halts (TM_from_str "1RB1RD_0RC0LC_1RD0LA_1LE0RE_0RF1LA_1LA0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16824_05 : ~halts (TM_from_str "1RB1RD_0RC0LD_0LD---_0LD1LE_0LF1RG_1RE1LF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16824_06 : ~halts (TM_from_str "1RB1RD_0RC0LD_0LD1RF_1LE0RB_0LA1LF_0RD1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16824_07 : ~halts (TM_from_str "1RB1RD_0RC0LD_0LD1RF_1LE0RB_0LA1LF_0RD1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16824_08 : ~halts (TM_from_str "1RB1RD_0RC0LD_0RD---_0LD1LE_0LF1RG_1RE1LF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16824_09 : ~halts (TM_from_str "1RB1RD_0RC0LD_0RD0LE_1LE1RF_0LF0RB_1RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16824_10 : ~halts (TM_from_str "1RB1RD_0RC0LD_0RD0RF_1LE1RA_0LF0RB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16824_11 : ~halts (TM_from_str "1RB1RD_0RC0LD_0RD0RG_1LE0RB_1LF0RB_0LA---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16824_12 : ~halts (TM_from_str "1RB1RD_0RC0LD_0RD0RG_1LE1RA_0LF0RB_0LA0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16824_13 : ~halts (TM_from_str "1RB1RD_0RC0LD_0RD0RG_1LE1RA_0LF0RB_0LA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16824_14 : ~halts (TM_from_str "1RB1RD_0RC0LD_0RD0RG_1LE1RA_0LF0RB_0LA0RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.
