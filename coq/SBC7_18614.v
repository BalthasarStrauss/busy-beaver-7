(* SBC7_18614.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18614) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=8 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18614_00 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD0RE_1LE1RG_1RC0LF_0LD0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 8%nat B C B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18614_01 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_0LE1RF_0LA1RC_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18614_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_1RE1RF_0LA1RC_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18614_03 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RE_1RC---_1RG1LF_0RF0LC_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18614_04 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RE_1RC0RG_1RD1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18614_05 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RA_0LA1RF_0RC0RF_0LC0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18614_06 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RA_0LA1RF_0RC0RF_0LC0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18614_07 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RA_0LA1RG_0RC0RF_0LC---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18614_08 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RF_0LA---_0RC0RD_0RG0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18614_09 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RF_0LA0RB_0RC1LD_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18614_10 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RF_0LA0RB_0RC1RB_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18614_11 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RF_0LA0RE_0RC1LD_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18614_12 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RF_0LA0RG_0RC1LD_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18614_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD0RF_1LA0RE_1RC0LF_0LB1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18614_14 : ~halts (TM_from_str "1RB0LE_0RC1RE_0LD0RD_1RE0LA_0RF0LG_1LC1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
