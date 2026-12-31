(* SBC7_18996.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18996) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18996_00 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA0LD_0LC0RE_0RG0LE_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18996_01 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA0LD_0LC1RD_0RG0LE_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18996_02 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA0LF_0LC0RB_1RG0LA_1RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18996_03 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA0RG_0LC1RB_0RD1RE_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18996_04 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LA_0LA0RC_1LE0LF_1LG1LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RA_0RA0LC_1RE0RF_1RG1RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18996_05 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0RE0RD_1LF0RC_0LG0LB_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18996_06 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0RE0RD_1LF0RC_0LG0LC_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18996_07 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0RE0RD_1LF0RC_0LG0LE_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18996_08 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0RE0RD_1LF0RC_0LG0RC_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18996_09 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0RE0RD_1LF0RC_0LG0RG_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18996_10 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0RE0RD_1LF0RC_0LG1LC_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18996_11 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0RE0RD_1LF0RC_0LG1LF_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18996_12 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0RE0RD_1LF0RC_0LG1RA_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18996_13 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0RE0RD_1LF0RC_0LG1RC_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18996_14 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LG_1RE0RA_1RF1RF_1LC0RA_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
