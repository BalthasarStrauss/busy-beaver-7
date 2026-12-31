(* SBC7_18125.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18125) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_00 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1RD_0RF---_0LG0RB_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_01 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1RD_0RF---_0LG0RB_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18125_02 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1RE_0RF---_0LG0RB_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_03 : ~halts (TM_from_str "1RB0LA_0RC1RC_0LD1RF_1LE0LG_1LG0LA_1RD---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_04 : ~halts (TM_from_str "1RB0LA_0RC1RC_0LD1RF_1LE0RB_1LF0LA_1RG---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_05 : ~halts (TM_from_str "1RB0LA_0RC1RC_0LD1RF_1LE0RB_1LF0LA_1RG---_1LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_06 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD1RA_0RC1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_07 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RC_0RF0RF_0LA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_08 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RC_1LC0RF_0LA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_09 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA0RB_1RF0RG_1LA0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_10 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RF---_0LG1RC_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_11 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA1LG_0RF---_0LG0RB_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18125_12 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD---_0LE0RG_1RA0LF_0LD0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RD1LA_1LG1RE_1LA0RF_0RG0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18125_14 : ~halts (TM_from_str "1RB0LA_1LC1LD_1RA0RB_0LC0RE_1RB1RF_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
