(* SBC7_15700.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15700) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15700_00 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_0LF1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15700_01 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_0LG---_0LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15700_02 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_0RG---_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15700_03 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_0RG---_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15700_04 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1LF1RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15700_05 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RG---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15700_06 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RG---_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15700_07 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RG---_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15700_08 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RG0LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15700_09 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RG1LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15700_10 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RG1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15700_11 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0LC_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E G [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15700_12 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0LC_0LG1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E G [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_15700_13 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0LC_1RA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15700_14 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0LF_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E G [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
