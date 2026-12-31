(* SBC7_16707.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16707) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16707_00 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RB0LC_1RG---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16707_01 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RB0LC_1RG0RE_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16707_02 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RB0LC_1RG1RA_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16707_03 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RC0LC_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16707_04 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RC0LC_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16707_05 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RC0LC_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16707_06 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RC0LC_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16707_07 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RC0LC_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16707_08 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RG0LC_0RD0RD_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16707_09 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RG0LC_0RD1RB_0LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16707_10 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RG0LC_0RD1RB_0LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16707_11 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RG0LC_0RD1RG_1LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16707_12 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RG0LC_1RG1RB_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16707_13 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1LA0LC_0RG1RA_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16707_14 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1LD0LC_0RG1RE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
