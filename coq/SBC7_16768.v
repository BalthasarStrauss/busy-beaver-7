(* SBC7_16768.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16768) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16768_00 : ~halts (TM_from_str "1RB1RC_1LA1RD_1RF1LD_0RG0LE_0LC1LA_0RE---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16768_01 : ~halts (TM_from_str "1RB1RC_1LA1RD_1RF1LD_0RG0LE_0LC1RE_1RA---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16768_02 : ~halts (TM_from_str "1RB1RC_1LA1RD_1RF1LD_0RG0LE_0LC1RE_1RG---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16768_03 : ~halts (TM_from_str "1RB1RC_1LA1RE_---1LD_1LA0LD_1LF1RA_0LE0RG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16768_04 : ~halts (TM_from_str "1RB1RC_1LA1RE_---1LD_1LA0LD_1LF1RA_1RB0RG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16768_05 : ~halts (TM_from_str "1RB1RC_1LA1RE_0LG0LD_1LG0RE_1RF---_1LC0RA_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16768_06 : ~halts (TM_from_str "1RB1RC_1LA1RE_0RD1LC_0RF0LB_1RF0RG_0LA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16768_07 : ~halts (TM_from_str "1RB1RC_1LA1RE_0RG1LD_1LE0LD_0RF0RF_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E C [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16768_08 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LE1LD_1RA0LC_1LD1RF_---1RG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_16768_09 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LF0LD_1LB0LB_0RC0RB_1LG1RD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16768_10 : ~halts (TM_from_str "1RB1RC_1LA1RE_1RD0LD_0RA0LE_1RF0RG_1LF0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16768_11 : ~halts (TM_from_str "1RB1RC_1LA1RE_1RD0LD_0RA0LE_1RF0RG_1LG---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16768_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_---0LD_0LE1LD_1RA1RE_0LE0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16768_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_---0LD_0LE1LD_1RA1RE_0RD0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16768_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_---0LD_0LE1LD_1RE1RF_1RA0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
