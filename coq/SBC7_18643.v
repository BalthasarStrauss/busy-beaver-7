(* SBC7_18643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18643_00 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_0RC0LA_1LF---_0RG0LF_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18643_01 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_0RC0LA_1LF---_1RC1LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18643_02 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_0RC0LA_1LF1LG_1RC0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18643_03 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_0RC0LA_1LF1LG_1RC0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18643_04 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD1LF_0RE1LG_1LF1RC_0LC0RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18643_05 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_---0LA_0LF1RG_0RB1RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18643_06 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_---0LA_0LF1RG_0RB1RC_1LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18643_07 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0LA0LA_0LF1RG_0RB0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18643_08 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0LC0LA_0LF0RG_0RB1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18643_09 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0LC0LA_0LF0RG_0RB1RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18643_10 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0LC0LA_0LF0RG_0RB1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18643_11 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0LE0LA_0LF0RG_0RB1RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18643_12 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0LE0LA_0LF0RG_0RB1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18643_13 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0LG0LA_0LF0RC_0RB1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18643_14 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RA_0LG0LA_0LF0RC_0RB1RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
