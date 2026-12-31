(* SBC7_13668.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13668) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13668_00 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD0RG_0RE1LF_1LF1RA_0LA---_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13668_01 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD0RG_0RE1LF_1LF1RA_0LA---_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13668_02 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD0RG_0RE1LF_1LF1RA_0LA---_0LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13668_03 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD0RG_0RE1RF_1LF1RA_0LA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13668_04 : ~halts (TM_from_str "1RB0LD_0RC1LC_0LD1LD_0RE1RF_1LF1RA_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D D A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13668_05 : ~halts (TM_from_str "1RB0LD_0RC1LC_0LD1RF_1LE1RG_1LA0LE_---0RD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RC_0RD1LF_1RE1LG_1RA0RE_---0LD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13668_06 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LB1LF_0RF0RC_1LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RB1RF_0LF0LC_1RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13668_07 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LB1LF_1RB0RC_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RB1RF_1LB0LC_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13668_08 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LB1LF_1RB0RC_1LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RB1RF_1LB0LC_1RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_13668_09 : ~halts (TM_from_str "1RB0LD_0RC1LC_1RD0RG_0LB1LE_1LF0RF_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RC_1LD0LG_0RB1RE_1RF0LF_0RA1RE_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [1;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13668_10 : ~halts (TM_from_str "1RB0LD_0RC1LC_1RD1RD_0RE1LF_1LF1RA_0LA0LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13668_11 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_0RE1RF_1LF---_0LA0RG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13668_12 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_1RE0RE_1LF0RG_1RF0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13668_13 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_1RE0RF_1LE0LA_0LC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13668_14 : ~halts (TM_from_str "1RB0LD_0RC1LD_0LD1RA_1RE0RF_1LE0LA_1LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
