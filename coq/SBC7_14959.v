(* SBC7_14959.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14959) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14959_00 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LE_0LC---_0RF1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14959_01 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LE_0LC---_1LF1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14959_02 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LE_0LC---_1RB1LF_1LA1LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14959_03 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LE_0LC---_1RE1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14959_04 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LE_0LC---_1RF1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14959_05 : ~halts (TM_from_str "1RB0RF_0LB0LC_0LD1RB_1RE1LF_0RF1LA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB0RC_0RD1LB_1LE1RF_0LF1RA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14959_06 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD1RE_1LA0RF_0RD0RG_0RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14959_07 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD1RE_1LA0RF_0RD1RG_0RC0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14959_08 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD1RE_1LA0RF_0RD1RG_0RC0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_14959_09 : ~halts (TM_from_str "1RB0RF_0LB1LC_1LD1LG_1LE1RA_0RD0LC_1RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1RC_1RD1RG_1RE1LA_0LD0RC_1LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14959_10 : ~halts (TM_from_str "1RB0RF_0LB1LC_1RD0LE_1RA0RD_0LA0RC_1LE0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1RC_1LD0RE_1LA0LD_0RA0LC_1RE0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14959_11 : ~halts (TM_from_str "1RB0RF_0LB1LC_1RD0LE_1RA0RD_0LA0RC_1LE0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1RC_1LD0RE_1LA0LD_0RA0LC_1RE0LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14959_12 : ~halts (TM_from_str "1RB0RF_0LB1LC_1RD0LE_1RA0RD_0LA0RC_1LE0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1RC_1LD0RE_1LA0LD_0RA0LC_1RE0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14959_13 : ~halts (TM_from_str "1RB0RF_0LB1LC_1RD0LE_1RA0RD_0LA0RC_1LE1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1RC_1LD0RE_1LA0LD_0RA0LC_1RE1LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14959_14 : ~halts (TM_from_str "1RB0RF_0LB1RC_0LD---_1RE1LD_1RF0LA_1LC1RG_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
