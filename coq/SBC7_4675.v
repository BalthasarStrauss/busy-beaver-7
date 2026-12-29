(* SBC7_4675.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4675) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4675_00 : ~halts (TM_from_str "1RB0RA_1LB1LC_1LD1LE_1LA1LG_0RF0RG_0LA1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB1RC_1RD1RE_1RA1RG_0LF0LG_0RA1LF_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4675_01 : ~halts (TM_from_str "1RB0RA_1LB1RC_0RA1RD_0RE0LF_0LF---_1LG0LC_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4675_02 : ~halts (TM_from_str "1RB0RA_1LB1RC_0RA1RD_1LE1RG_1RA0LF_1LE0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4675_03 : ~halts (TM_from_str "1RB0RA_1LC---_0LD1LC_1RD1RE_1RG0RF_1RE0RD_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_4675_04 : ~halts (TM_from_str "1RB0RA_1LC---_1LF0RD_1RF1RE_0RD0RC_0LG0LA_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4675_05 : ~halts (TM_from_str "1RB0RA_1LC0LB_0LF1RD_1LB0RE_1LC0RA_1RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RB_0RF1LD_1RB0LE_1RC0LA_1LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_4675_06 : ~halts (TM_from_str "1RB0RA_1LC0LB_0LF1RD_1LB0RE_1LC0RA_1RE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RB_0RF1LD_1RB0LE_1RC0LA_1LE0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_4675_07 : ~halts (TM_from_str "1RB0RA_1LC0LB_0LF1RD_1LB1RE_0LC1LA_1RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RB_0RF1LD_1RB1LE_0RC1RA_1LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_4675_08 : ~halts (TM_from_str "1RB0RA_1LC0LB_0LF1RD_1LB1RE_1LB1LA_1RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RB_0RF1LD_1RB1LE_1RB1RA_1LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4675_09 : ~halts (TM_from_str "1RB0RA_1LC0LC_0LE0RD_1RA1LC_1LD1LF_0LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RC_0RE0LD_1LA1RC_1RD1RF_0RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4675_10 : ~halts (TM_from_str "1RB0RA_1LC0LC_0LE0RD_1RA1LC_1LD1LF_0LG---_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RC_0RE0LD_1LA1RC_1RD1RF_0RG---_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4675_11 : ~halts (TM_from_str "1RB0RA_1LC0LC_0LE0RD_1RA1LC_1LD1LF_0LG---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RC_0RE0LD_1LA1RC_1RD1RF_0RG---_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4675_12 : ~halts (TM_from_str "1RB0RA_1LC0LC_0LE0RD_1RA1LC_1LD1LF_0LG---_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RC_0RE0LD_1LA1RC_1RD1RF_0RG---_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4675_13 : ~halts (TM_from_str "1RB0RA_1LC0LC_0LE0RD_1RA1LC_1LD1LF_0LG---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RC_0RE0LD_1LA1RC_1RD1RF_0RG---_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4675_14 : ~halts (TM_from_str "1RB0RA_1LC0LC_0LF0RD_1RA0LE_0RB0RD_1LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RC_0RF0LD_1LA0RE_0LB0LD_1RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
