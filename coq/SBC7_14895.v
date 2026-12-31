(* SBC7_14895.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14895) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14895_00 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1LD0LC_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14895_01 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1LD0LF_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14895_02 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD1RG_0LA0RB_0LF---_1RE0LB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14895_03 : ~halts (TM_from_str "1RB0RE_0RC1RE_1RD0LE_1LC0RG_0RF1RB_0LD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14895_04 : ~halts (TM_from_str "1RB0RE_0RC1RE_1RD0LE_1LC0RG_0RF1RB_0LD1RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14895_05 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD0LG_1LE0LB_1RB1LC_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LF_0RD0RG_1RE0RB_1LB1RC_0RA1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14895_06 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD1LD_1LE0LF_1RC0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=0100 d1a=- *)
Lemma sbc7_14895_07 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD1RG_0LE0LD_1RG0LF_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LF_0RD1LG_0RE0RD_1LG0RF_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;0;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_14895_08 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LB0LD_1LE0LF_1RA0LC_0RE1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14895_09 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0RG_1RA1RF_1LC1RB_0RE0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14895_10 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1RA_0LA0RG_0LC0LD_0LE---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14895_11 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1RA_0LA1LF_0LC0RC_1LA0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14895_12 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1RG_0LA0RB_0LF0LC_1LA---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14895_13 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1RG_0LA0RB_0LF0LC_1LA---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14895_14 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1RG_0LA0RB_0LF0LC_1LA---_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
