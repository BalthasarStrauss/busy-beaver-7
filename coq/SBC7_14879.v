(* SBC7_14879.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14879) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14879_00 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RG_0LA0RB_0LF---_0LB1RA_0RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_01 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RG_0LA0RB_0LF---_0LB1RB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_02 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RG_0LA1RE_0LF---_0LB0RB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_03 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RG_0LA1RE_0LF---_0LB0RB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_04 : ~halts (TM_from_str "1RB0RE_0RC1LD_1RD---_0LA0RG_1LF1LC_1LA0RC_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_05 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_06 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD1RA_1RE0LD_1LF0RG_1RD0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14879_07 : ~halts (TM_from_str "1RB0RE_0RC1LE_0RD0RB_1LA1RG_0LD0LF_0LA0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_08 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD0LG_1RA---_1LF1LB_0LB1RC_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD0RG_1LA---_1RF1RB_0RB1LC_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_09 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD0RG_1RA0LB_0LF0RC_1RC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD0LG_1LA0RB_0RF0LC_1LC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_10 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RA_0LA---_0LF0RF_0LG0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_11 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RA_0LA---_0LF0RG_0LB0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_12 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RA_0LA---_0LF0RG_1RE0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_13 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RA_0LA---_1LF0RG_0LB0LC_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14879_14 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RA_0LA---_1LF0RG_0LB0LC_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
