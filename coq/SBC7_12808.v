(* SBC7_12808.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12808) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_00 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA0RB_0RF---_1LG1RC_0LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_01 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA1LF_1RD---_0RC0RG_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_02 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RE_1LA0LE_0RF0RD_0RG---_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_03 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RE_1LA0RC_---0RF_1RG0RD_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RG0RG_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_05 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RG1RD_0LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_06 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_---0RD_0LG0RD_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_07 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RF_1RE0RB_0LE1LA_0RD0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_08 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RF_1RE0RB_0LE1LA_0RD0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_09 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RF_1RE0RB_0LE1LA_0RD1RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_10 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD0RF_0RE1LD_0LA1RC_0LE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_11 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RE_0RE0LF_0LA1RC_0RG0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12808_12 : ~halts (TM_from_str "1RB0LA_1LC---_0LD1LD_1RE0RG_1RF0RC_1RC0RD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_13 : ~halts (TM_from_str "1RB0LA_1LC---_0RE0LD_1RC1RE_0LA1RF_0RG1RA_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12808_14 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RF0RD_1RB1LE_0LF0RC_1RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
