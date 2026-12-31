(* SBC7_14392.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14392) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14392_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB0LB_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14392_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB0LD_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14392_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB0LF_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14392_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB0LG_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14392_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB1LC_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14392_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RC0LD_1LA0RF_1RD---_0RB1LC_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14392_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RD0LC_0RB0LF_1RF---_1LA0LG_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14392_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RD0LC_0RB0LF_1RF---_1LA0RD_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14392_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RD0LC_0RB0LF_1RF---_1LA0RD_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14392_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RD0LC_0RB0LG_1RF---_1LA0RD_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14392_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RD0LC_0RB0LG_1RF---_1LD0LG_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14392_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RD0LC_0RB0LG_1RF---_1LD0RD_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14392_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RD0LC_0RB0LG_1RF---_1LF0LG_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14392_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RD1LD_1LA0LC_1LF1RC_1LD0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LD1RD_1RA0RC_1RF1LC_1RD0RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E D A [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14392_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1LA---_0LF1LE_0RA0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1RA---_0RF1RE_0LA0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
