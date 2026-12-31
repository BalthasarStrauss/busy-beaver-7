(* SBC7_19994.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19994) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19994_00 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LD0RA_---1RE_1LF0RB_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19994_01 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LD0RA_---1RE_1LF0RB_1RE0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19994_02 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LD0RA_---1RE_1LF0RB_1RG0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19994_03 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD---_1LE0RE_0LB0RF_0LB1RA_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD---_1RE0LE_0RB0LF_0RB1LA_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19994_04 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD0LA_1LE0RE_0LB0LF_0RB---_0RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD0RA_1RE0LE_0RB0RF_0LB---_0LG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19994_05 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD0RA_1LE0RE_0LB0LF_0RB---_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD0LA_1RE0LE_0RB0RF_0LB---_0RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19994_06 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD1RA_1LE0RE_0LB0LF_0RB---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD1LA_1RE0LE_0RB0RF_0LB---_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19994_07 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LB0RF_1LA1RE_1LB0LE_1RB0RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19994_08 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LD1LG_1LF0RE_---1RD_1LA1RF_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_1RD1RG_1RF0LE_---1LD_1RA1LF_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19994_09 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD1RF_0LE0LE_1LA0RC_1LC0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD1LF_0RE0RE_1RA0LC_1RC0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A E [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_19994_10 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0LF_1RE0RF_1LB---_1RB0LA_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0RF_1LE0LF_1RB---_1LB0RA_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [1] [1] [1;0;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19994_11 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD0RF_1LE0LD_0LA0RF_0LD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_1RD0LF_1RE0RD_0RA0LF_0RD0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19994_12 : ~halts (TM_from_str "1RB1LG_1RC1LG_0RD1RC_1LE0RB_0RE1LF_0LA---_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_19994_13 : ~halts (TM_from_str "1RB1LG_1RC1LG_1RD---_0RE0LE_1RF0RB_0LB0LA_0LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19994_14 : ~halts (TM_from_str "1RB1LG_1RC1RA_0RD1RD_1RE0RC_1RF0LA_0LE---_1LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
