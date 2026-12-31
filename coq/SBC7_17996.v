(* SBC7_17996.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17996) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17996_00 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RD_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17996_01 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RE1RF_1RF0RF_0RA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17996_02 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RE1RG_1RF0RD_0LD1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17996_03 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LA0RB_1RE---_1LA0RF_1RG1RA_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17996_04 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0RD_1LC1RF_---1RF_1RC0RG_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17996_05 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RA1LD_0LE0RB_1LA1LG_1RD1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17996_06 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RA1LD_0LE0RB_1LA1RE_1RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17996_07 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB0RG_1RF---_1LA1LD_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17996_08 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB0RG_1RF---_1LA1LD_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17996_09 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LA_1RF---_1LC0LG_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17996_10 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LA_1RF0RG_1LA0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17996_11 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LA_1RF0RG_1LC0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17996_12 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LA_1RF0RG_1LC1LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17996_13 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RD0RB_1RE1LA_0LD1LC_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17996_14 : ~halts (TM_from_str "1RB0LA_0RC---_0LD1RF_1LE0RB_1LF0LA_0RG1RA_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
