(* SBC7_18847.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18847) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18847_00 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD0LF_1RE0LA_1LC---_1LG1LC_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18847_01 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD0LG_0LE---_1RF1LE_0RA0LC_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18847_02 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD0LG_0LE---_1RF1LE_0RA0LC_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18847_03 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD1LC_1RE0RE_0LF1LG_0RA0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18847_04 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD1LC_1RE1RG_0LF---_0RA0LC_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18847_05 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD1LG_0LE---_1RF1LE_0RA0LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18847_06 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD0LE_1RE---_1LF1RE_1RA0LE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18847_07 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD0LG_1RE1RB_0LF---_1RA1RG_1LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18847_08 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD0LG_1RE1RB_1LF---_1RA1RG_1LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18847_09 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD1LC_1LD1RE_---0RF_1RA0LG_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18847_10 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD1LF_1RE---_1LF1RE_1RA0LE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18847_11 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD1LG_1RE---_1LF1RE_1RA0LE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18847_12 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1RE_1RA1RC_0LF---_0RG1LF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18847_13 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1RG_1RA0LE_1LC1RF_0RE0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18847_14 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD0LG_1RE0LA_1LF---_1RA0LG_1LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
