(* SBC7_17000.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17000) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_00 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_0LA0RF_0LB---_0RC1RE_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_01 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_0LA0RF_0LB---_0RC1RE_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_02 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_0LA0RF_0LF---_0RC0LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_03 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_0LE0RB_1RB1RF_1LD---_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_04 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_1LA0RB_0RC0LE_---1RB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_05 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_1LA0RB_0RC0LE_---1RB_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_06 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_1LA0RB_0RC0LE_---1RB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_07 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_1LA0RB_0RC0LE_---1RB_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_08 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_1LA0RB_0RC0LE_---1RB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_09 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_1LA0RB_0RC0LE_---1RE_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_10 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_1LA0RB_0RC0LE_---1RE_0RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_11 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_1LA0RB_0RC0LE_---1RE_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_12 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_1LA0RB_0RC0LE_---1RE_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17000_13 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_1LA0RB_0RC0LE_---1RE_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17000_14 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD0RC_0LA0RG_1LB---_1LD0LE_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
