(* SBC7_14866.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14866) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14866_00 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA0RG_0LC---_0RC0RD_0LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14866_01 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA0RG_0LC---_0RC1RB_0LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_14866_02 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA0RG_0LC---_0RC1RF_0LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14866_03 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA1LG_0LC---_0LG0LC_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14866_04 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA1LG_0LC---_0RC0LA_0RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14866_05 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA1LG_0LC0LC_0RC---_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14866_06 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA1RE_0LC0LG_0RC0RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14866_07 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA1RE_0LC0LG_0RC1RB_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14866_08 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA1RE_0LC0LG_0RC1RF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14866_09 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA1RF_0LC---_0RC0LG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14866_10 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA1RG_0LC---_0LG0LC_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14866_11 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA1RG_0LC---_0RC0LC_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14866_12 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LA1RG_0LC0LC_0RC---_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14866_13 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RA_0LE1LC_0LF0LD_1LB1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1LA_0RE1RC_0RF0RD_1RB1LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14866_14 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RB_0LA0LB_1LF---_0LC0RG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1LB_0RA0RB_1RF---_0RC0LG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C D [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.
