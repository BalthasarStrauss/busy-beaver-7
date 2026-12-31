(* SBC7_18015.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18015) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18015_00 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LA0LD_0RE1RD_1RF---_1LA0RA_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18015_01 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RF0LE_1LD1RE_0RC1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18015_02 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_0RB1RC_1RF1LG_1RB0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18015_03 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LB_1RC1LF_1RE0LG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18015_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LB_1RC1RF_0LF0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18015_05 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC0LG_0LG---_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18015_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC0LG_0LG---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18015_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0RC_1RF0LF_1LG1RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18015_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RC_1RC1LF_0LG---_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18015_09 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RC_1RC1RF_0LG---_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18015_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC0LF_1LG---_0LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18015_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC0LG_1LA---_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18015_12 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC0RB_1RG---_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18015_13 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC1LB_0RG---_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18015_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RA1RD_1LA0LD_1RF---_1LD0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
