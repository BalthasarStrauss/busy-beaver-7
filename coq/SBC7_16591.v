(* SBC7_16591.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16591) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16591_00 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD1RF_0LE0RG_0RF0LB_0LA0RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16591_01 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD0RE_0LA1LF_0LA0RD_0LG---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RE_1RD0LE_0RA1RF_0RA0LD_0RG---_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16591_02 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD0RG_0LA0LB_---0LF_0LB1LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RE_1RD0LG_0RA0RB_---0RF_0RB1RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16591_03 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RE_0LA0RG_0RD0LF_0RC0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16591_04 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RE_0LE---_0RF1LF_0LA0RG_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16591_05 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA---_0RC0LE_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16591_06 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA---_0RC0LE_0RG0RD_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16591_07 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RB_---0LF_0RD0LG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16591_08 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RB_---0LF_0RD0LG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16591_09 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RB_---0LF_0RD1LG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16591_10 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RB_---1LF_0RD1RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16591_11 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RB_0RC0LE_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16591_12 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RB_0RC0LE_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16591_13 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RB_0RC0LE_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16591_14 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RB_0RC0LE_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
