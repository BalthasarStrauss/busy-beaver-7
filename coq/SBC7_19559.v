(* SBC7_19559.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19559) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19559_00 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA0RE_0RF0LC_0RG---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19559_01 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA0RE_0RF0LC_0RG---_1LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19559_02 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA0RE_0RF0LC_0RG---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19559_03 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA0RE_0RF0LG_0RC---_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19559_04 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA0RE_0RF0LG_0RG---_1LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19559_05 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA0RE_0RF0LG_0RG---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19559_06 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA0RE_1RF0LC_0LG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19559_07 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA1RE_0LF0LA_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19559_08 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA1RE_0LF0LA_0RG0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19559_09 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA1RE_0RF0LA_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19559_10 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LA1RE_1LF0LA_0RC0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19559_11 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LE0RF_1RB1LD_0RG0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19559_12 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RA_0LE0RG_1RF1LD_0RC---_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19559_13 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RE_0LA0RF_1RB0LA_0RG0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19559_14 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RE_0LA0RF_1RB0RG_0RB0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
