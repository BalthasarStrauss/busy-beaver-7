(* SBC7_19612.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19612) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19612_00 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB---_1RF1LE_0RB1LA_1RG0RD_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19612_01 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB1LA_0LF0RE_0LC1RG_1RB1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RB1RA_0RF0LE_0RC1LG_1LB1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19612_02 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB1LA_0LF0RE_0LC1RG_1RB1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RB1RA_0RF0LE_0RC1LG_1LB1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19612_03 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB1LA_0LF0RE_0LC1RG_1RB1RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RB1RA_0RF0LE_0RC1LG_1LB1LE_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19612_04 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB1RE_0LA1LD_0RF0RG_1RB1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19612_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1LA_0LE1RF_0LA0RD_1RE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19612_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1LA_0LE1RF_1RD0LA_0RG0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19612_07 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RA_1RB0LA_---1LF_1RG0LA_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_19612_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RA_1RB1RE_---1LF_1RG0LA_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19612_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RA_1RB1RE_0RG1LF_1RD0LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_19612_10 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RG_1LE0RG_1LF1LE_1RC0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LG_1RE0LG_1RF1RE_1LC0RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_19612_11 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RA_1LE0RG_1LF1LE_1RC0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD1LA_1RE0LG_1RF1RE_1LC0RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_19612_12 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RA_1LE0RG_1LF1LE_1RD0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD1LA_1RE0LG_1RF1RE_1LD0RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001010 d1a=- *)
Lemma sbc7_19612_13 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RG_0RB0RE_0LD1RD_1LA1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001010 d1a=- *)
Lemma sbc7_19612_14 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RG_0RB0RE_0LE1RD_1LA1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.
