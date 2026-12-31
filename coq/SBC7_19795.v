(* SBC7_19795.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19795) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19795_00 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19795_01 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1LE1LG_0LF---_0RA0RA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1RE1RG_0RF---_0LA0LA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19795_02 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1LE1LG_0LF---_0RA0RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1RE1RG_0RF---_0LA0LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19795_03 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1LE1LG_0LF---_1RE0RA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1RE1RG_0RF---_1LE0LA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19795_04 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1LE1LG_0LF---_1RG0RA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1RE1RG_0RF---_1LG0LA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19795_05 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LF0RD_0RB1LE_0LF---_1RD0LA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19795_06 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LF0RD_0RB1LE_0LF---_1RD0LA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19795_07 : ~halts (TM_from_str "1RB1LE_1LC1RG_0RC1RD_0RF0LA_1RC1LB_1RA1RC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [1] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19795_08 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0LC_0RA0LB_1RF---_1LC0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD0RC_0LA0RB_1LF---_1RC0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19795_09 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0LC_1LE1LG_0LF---_0RA0RA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD0RC_1RE1RG_0RF---_0LA0LA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19795_10 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RF0LD_1LE1RG_0LC1LG_1RD---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_1LF0RD_1RE1LG_0RC1RG_1LD---_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19795_11 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RF1RD_---1LA_0LB1LG_0LB0RA_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19795_12 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RF1RD_---1LA_0LB1LG_1LE0RA_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19795_13 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LA_1LE1RG_1RA0LF_1LC0LD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19795_14 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LG_0RE0RE_1LF1LG_1LD0LF_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0LD0RG_0LE0LE_1RF1RG_1RD0RF_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.
