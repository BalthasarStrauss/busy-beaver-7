(* SBC7_16892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16892_00 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB0RF_1LE0LG_1LB0LD_0RA1LE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16892_01 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB0RF_1LE0LG_1LB0LD_0RA1LE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16892_02 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LB0RF_1LE0LG_1RF0LD_0RA1LC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=010011 d1a=- *)
Lemma sbc7_16892_03 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LC1LA_0LB1LE_0LD0LF_0LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RC1RA_0RB1RE_0RD0RF_0RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B D [1] [0] [0;1;0] [0] [0;0;1;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=010011 d1a=- *)
Lemma sbc7_16892_04 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LC1LA_0LB1LE_0LD0LF_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RC1RA_0RB1RE_0RD0RF_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B D [1] [0] [0;1;0] [0] [0;0;1;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=010011 d1a=- *)
Lemma sbc7_16892_05 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LC1LA_0LB1LE_0LG0LF_0LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RC1RA_0RB1RE_0RG0RF_0RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B D [1] [0] [0;1;0] [0] [0;0;1;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=010011 d1a=- *)
Lemma sbc7_16892_06 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LC1LA_0LB1LE_0LG0LF_0LD1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RC1RA_0RB1RE_0RG0RF_0RD1LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B D [1] [0] [0;1;0] [0] [0;0;1;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=101001 d1a=1 *)
Lemma sbc7_16892_07 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LC1LA_0LB1LE_0LG0LF_0LD1RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RC1RA_0RB1RE_0RG0RF_0RD1LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A B [0] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=010011 d1a=- *)
Lemma sbc7_16892_08 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LC1LA_0LB1LE_0LG0LF_0LD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_1RC1RA_0RB1RE_0RG0RF_0RD1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B D [1] [0] [0;1;0] [0] [0;0;1;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16892_09 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD0LE_0LC0LB_---1LF_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16892_10 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD0LE_0LC0LB_1RF1LE_---1RG_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16892_11 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD0LG_0RE0RB_1RF---_1LC0LF_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16892_12 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD1LB_1LE0RB_1LF0LD_---0LG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16892_13 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD1RD_0RE0RB_1RF0LE_0LG---_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16892_14 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD1RD_1RE0RB_0LF0RG_0LA1LF_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
