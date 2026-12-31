(* SBC7_18982.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18982) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18982_00 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0RD1LE_1LA0LC_0RG0RB_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18982_01 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0RD1LE_1LA1LF_0RG0RB_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_18982_02 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD0RE_0LA1LC_1LA0LE_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_18982_03 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD0RE_0LA1LC_1LA0LE_0RB1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18982_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1LD_0RB1LE_0LF0RA_1RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18982_05 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1RG_0LF1LE_0RE0LC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18982_06 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0RG_0LE1RF_0LB1LE_1RC0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18982_07 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD1RG_1LE1LE_1LA0LD_1RB0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18982_08 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD---_0LA1LE_1LA0LF_0RE0LD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18982_09 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD---_0LA1LE_1LA0LF_1RE0LD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_18982_10 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD0LD_1RF1LE_1LA0LC_0RB---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_18982_11 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD0LD_1RF1LE_1LA0LC_0RB---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_18982_12 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD0RE_0LA1LC_1LA0LF_1LA---_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_18982_13 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD0RE_0LA1LC_1LA0LF_1LA---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18982_14 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD---_0LE1RG_1LF0LA_0LB1LF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
