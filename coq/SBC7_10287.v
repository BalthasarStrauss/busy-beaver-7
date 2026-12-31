(* SBC7_10287.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10287) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10287_00 : ~halts (TM_from_str "1RB1LG_0RC0RG_1LD1RB_1RE0LF_0RC1RC_---0LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1RD1LB_1LE0RF_0LC1LC_---0RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_10287_01 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD---_0RE0LF_1LF1LC_1LA0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD---_0LE0RF_1RF1RC_1RA0LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_10287_02 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD---_0RE0LF_1LF1RB_1LA0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD---_0LE0RF_1RF1LB_1RA0LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10287_03 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD0LE_1RE0RA_1LC1RF_0LC---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10287_04 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD0LF_1RE0RA_0LC---_1LC1LB_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10287_05 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD0LF_1RE0RA_0LC---_1LC1RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10287_06 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD0LG_1RE---_1LF1RA_0RD0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10287_07 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD0RE_0LC---_0LF0RA_1RE0LG_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10287_08 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD1RA_0RE0RF_1LC---_0LG0RB_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10287_09 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD1RA_0RE0RF_1LC---_0LG0RB_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10287_10 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD1RA_1RE0RF_0LD---_0LG0RB_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10287_11 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD1RA_1RE0RF_0LD---_0LG0RB_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10287_12 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD1RA_1RE0RF_0RF---_0LG0RB_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10287_13 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD1RA_1RE0RF_0RF---_0LG0RB_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10287_14 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LE_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RE_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
