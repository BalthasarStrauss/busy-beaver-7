(* SBC7_12925.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12925) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12925_00 : ~halts (TM_from_str "1RB0LA_0RC1LE_0LD1RF_1LE0LF_1RC0LA_1RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12925_01 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA0LA_0RF---_1LC0RB_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12925_02 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1LE_1RD0RF_---0RB_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12925_03 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1RD_0RF---_0LG0RB_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12925_04 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1RG_0RF---_0LG0RB_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12925_05 : ~halts (TM_from_str "1RB0LA_0RC1RB_1RD1RG_1LE1LE_0RC0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12925_06 : ~halts (TM_from_str "1RB0LA_0RC1RC_0LD1RF_1LE0LG_1RC0LA_1RD---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12925_07 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD1RF_1RG---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_12925_08 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RF0RD_0LF1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_12925_09 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RF0RD_0LG1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F D [0] [0] [1;0;1;0] [0] [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12925_10 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RE_1LA0RB_0RF---_1LF1RG_0LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12925_11 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA1LG_0RD---_1RD0LC_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12925_12 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_---0RD_0RG0RD_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12925_13 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_---1LB_0LG0RD_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12925_14 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_0LA0RD_1RB0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.
