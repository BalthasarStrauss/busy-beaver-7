(* SBC7_18064.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18064) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18064_00 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RG_0LE0RF_1RF0LF_0RC0LF_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18064_01 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RG_1RE1RF_1RG0LB_1LA0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18064_02 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LA1LA_0RF---_0LG0RD_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18064_03 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LA1LA_0RF---_1LG0RD_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18064_04 : ~halts (TM_from_str "1RB0LA_0RC1LA_0LD1RF_1LE0RB_1LF0RB_0RG---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18064_05 : ~halts (TM_from_str "1RB0LA_0RC1LA_0LD1RF_1LE0RB_1LF1RB_0RG---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18064_06 : ~halts (TM_from_str "1RB0LA_0RC1LA_0LD1RF_1LE0RB_1RC0RB_0RG---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18064_07 : ~halts (TM_from_str "1RB0LA_0RC1LD_0LD1RF_1RE0LA_0LB1RF_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18064_08 : ~halts (TM_from_str "1RB0LA_0RC1LF_0LD1RE_1LA0LF_1RD---_1RC0RG_0RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18064_09 : ~halts (TM_from_str "1RB0LA_0RC1LF_0LD1RE_1LA0RB_0RD---_1RC1LG_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18064_10 : ~halts (TM_from_str "1RB0LA_0RC1LF_0LD1RE_1LA0RB_0RF---_0LG1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18064_11 : ~halts (TM_from_str "1RB0LA_0RC1LF_0LD1RE_1LA0RB_0RF---_0LG1RC_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18064_12 : ~halts (TM_from_str "1RB0LA_0RC1LF_0LD1RE_1LA0RB_0RF---_1LG1RC_0LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18064_13 : ~halts (TM_from_str "1RB0LA_0RC1LF_0LD1RE_1LA0RB_0RF---_1LG1RC_1RG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18064_14 : ~halts (TM_from_str "1RB0LA_0RC1LF_0LD1RE_1LA0RB_0RF---_1RG1RC_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
