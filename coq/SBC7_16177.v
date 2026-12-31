(* SBC7_16177.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16177) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16177_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA---_0LF1LF_0RB1LG_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16177_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA---_0LF1LF_0RB1RA_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16177_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA---_0LF1LF_0RB1RA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16177_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA---_0LF1RF_0RB1LF_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16177_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA0LA_0RF0LE_1RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16177_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA0LE_0RF0LE_1RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16177_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA0LE_0RF0LE_1RD0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16177_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA0LF_0RF0LE_1RD1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16177_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA0LF_0RF1RD_---0LG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16177_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0LA0RF_0RD1LE_0LC0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16177_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RA_0RA0LF_0RF1RD_1LG0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16177_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA0RC_0LF1LF_0RC0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA0LC_0RF1RF_0LC0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16177_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA0RD_0LF---_1LC0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA0LD_0RF---_1RC0RD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16177_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA0RD_0LF1LF_1LC0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA0LD_0RF1RF_1RC0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010101 d1=001001 d1a=- *)
Lemma sbc7_16177_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RC_0LA1LB_0LF---_0LB0LC_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B C [1] [1] [0;1] [1] [0;1;0;1;0;1] [0;0;1;0;0;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1;0;1] 15000%N. Qed.
