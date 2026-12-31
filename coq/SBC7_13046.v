(* SBC7_13046.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13046) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13046_00 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0RC_1RG0RF_0LE0RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F C [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13046_01 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA0LA_0RF---_1LC0RG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13046_02 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA0LF_1RD---_0RG0RF_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13046_03 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA1LF_1RD---_0RC0RG_0LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13046_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RE_1LA0RG_1RF0RD_1LE---_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13046_05 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA1LG_0RD---_1RD0RD_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13046_06 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RG_0LE---_0RF1RF_1LA0RB_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13046_07 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_---0RD_0RG1LC_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13046_08 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA---_0RF0LE_0RD0RB_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13046_09 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LF_0RF---_1RG0RB_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13046_10 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0LA_1RE0LE_1LA0RF_1LG0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13046_11 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD0LA_0RE---_0LA1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13046_12 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RE_0RE1LF_0LA1RC_0RE0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13046_13 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RF_0RE1LF_0LA1RC_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13046_14 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1RF_0RE1LG_0LA1RC_0LA---_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
