(* SBC7_20258.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20258) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20258_00 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RF_1RE1LA_1LA0RB_0RE0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20258_01 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RC_0LA0RF_1LB---_1RC1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_20258_02 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RG_1LE0RA_0LB0LB_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_20258_03 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RG_1LE0RA_0LB0LB_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011110 d1a=- *)
Lemma sbc7_20258_04 : ~halts (TM_from_str "1RB1RE_1RC0LG_0LD0RA_1LB1LD_---0RF_0LA0RC_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RG_0RD0LA_1RB1RD_---0LF_0RA0LC_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;1;1] [0] [0;1;1;1;0;0] [0;1;1;1;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011110 d1a=- *)
Lemma sbc7_20258_05 : ~halts (TM_from_str "1RB1RE_1RC0LG_0LD0RA_1LB1LD_---0RF_0LA0RC_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RG_0RD0LA_1RB1RD_---0LF_0RA0LC_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;1;1] [0] [0;1;1;1;0;0] [0;1;1;1;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20258_06 : ~halts (TM_from_str "1RB1RE_1RC0LG_0RD1LF_1LE1RC_0LC---_0LB1LA_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RG_0LD1RF_1RE1LC_0RC---_0RB1RA_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01111 d1=11111 d1a=1 *)
Lemma sbc7_20258_07 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD0RA_1RA1LD_1RC0RF_---0RG_1LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1;1;1;1] [1] [0;1;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_20258_08 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1LE_1RB1LD_1LC0LF_1LG1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_0RD1RE_1LB1RD_1RC0RF_1RG1RD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_20258_09 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1LE_1RB1LD_1LC0LF_1LG1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_0RD1RE_1LB1RD_1RC0RF_1RG1LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E A [0] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20258_10 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RE_0LA1LD_0RF0RB_1RG0LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20258_11 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RE_0LA1LD_1RF0RB_0RG0LD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20258_12 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RE_0LA1LD_1RF0RB_1RG0LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_20258_13 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1LE_1RE0LC_1LC0LF_1LG1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1RE_1LE0RC_1RC0RF_1RG1RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E C [0] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_20258_14 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1LE_1RE0LC_1LC0LF_1LG1LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1RE_1LE0RC_1RC0RF_1RG1RA_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E C [0] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.
