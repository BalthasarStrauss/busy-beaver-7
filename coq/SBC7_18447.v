(* SBC7_18447.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18447) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18447_00 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LA1RC_1LE1LB_1RB---_1RG1RA_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18447_01 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LC1RD_0RE1LF_1LF1RA_0LA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18447_02 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LE1RD_0RE1LF_1LF1RA_0LA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18447_03 : ~halts (TM_from_str "1RB0LD_0LC0RF_1RB1RD_0RE1LF_1LF1RA_0LA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18447_04 : ~halts (TM_from_str "1RB0LD_0LC0RF_1RD1RC_1LA0LE_0LC---_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18447_05 : ~halts (TM_from_str "1RB0LD_0LC0RF_1RD1RC_1LA0LE_0LC---_1RG0LE_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18447_06 : ~halts (TM_from_str "1RB0LD_0LC0RF_1RD1RD_0RE1LF_1LF1RA_0LA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18447_07 : ~halts (TM_from_str "1RB0LD_0LC0RG_---1RD_0RE1LF_1LF1RA_0LA1RG_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18447_08 : ~halts (TM_from_str "1RB0LD_0LC0RG_0LA1RD_0RE1LC_1LF1RA_0RD---_0LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18447_09 : ~halts (TM_from_str "1RB0LD_0LC0RG_0RD1RD_0RE1LF_1LC1RA_0LA---_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18447_10 : ~halts (TM_from_str "1RB0LD_0LC0RG_0RD1RD_0RE1LF_1LF1RA_0LA---_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18447_11 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LB1RD_0RE1LF_1LF1RA_0LA---_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18447_12 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RD1RC_1LE0RA_1RD0LF_1LE0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18447_13 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RD1RC_1LE0RA_1RD0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18447_14 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RC1RD_1LA0RE_0RA0RF_1RE1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
