(* SBC7_13879.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13879) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13879_00 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_1LE0RB_1RA1RB_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13879_01 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_1LE0RB_1RA1RB_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13879_02 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_1LE0RB_1RA1RB_0RD1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13879_03 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_1LE0RB_1RA1RB_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13879_04 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_1LE0RG_1RA1RB_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13879_05 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_1LE0RG_1RA1RB_0RD1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13879_06 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_1LE0RG_1RA1RB_0RD1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13879_07 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_1LE0RG_1RA1RB_0RD1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13879_08 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RF_1LE0RG_1RA1RB_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13879_09 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RA_1RF0LB_0RD---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13879_10 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RA_1RF0LB_0RD---_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13879_11 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RA_1RF0LB_0RD---_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13879_12 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RA_1RF0LB_0RD---_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13879_13 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RF_1RF0LB_0RD---_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13879_14 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RF_1RF0LB_0RD---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
