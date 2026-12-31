(* SBC7_13572.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13572) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13572_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD---_1RE0LF_1LD0RA_1LD1RE_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13572_01 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD---_1RE0LF_1LD0RA_1LD1RF_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13572_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD0RF_0LE0LE_0LF---_1LA1LD_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13572_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD0RF_0LE0LE_0LF---_1LA1LD_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13572_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD1LE_1LE1RA_0LF0RB_0LA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13572_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD1LE_1LE1RA_0LF0RB_0LA0RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13572_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA0LD_0RE1RC_1RF---_1RA0RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13572_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA0LD_0RE1RC_1RF0RE_1RA1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13572_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA0LD_0RE1RC_1RF0RG_1RA1RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13572_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0LD_1RF1RE_0RA1LE_---0RA_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13572_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0LD_1RF1RE_0RA1LE_---0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13572_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0LE_1RF0LC_1LD0RC_0RC0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13572_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0LE_1RF0LC_1LD0RE_0RC0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13572_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0LE_1RF0LC_1LD0RE_1LB0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13572_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0LF_0LF0LE_1RA1LD_0RA1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
