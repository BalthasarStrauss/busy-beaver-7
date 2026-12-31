(* SBC7_16649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16649_00 : ~halts (TM_from_str "1RB1RB_1RC0LG_0LD1LE_0LB0RE_1RF0LD_1LB0LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RG_0RD1RE_0RB0LE_1LF0RD_1RB0RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16649_01 : ~halts (TM_from_str "1RB1RB_1RC0LG_0RD1RE_1LE1RC_0LF1RC_---1LB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RG_0LD1LE_1RE1LC_0RF1LC_---1RB_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16649_02 : ~halts (TM_from_str "1RB1RB_1RC0LG_1LD0RE_1LF0LE_0RC1LB_1LB---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RG_1RD0LE_1RF0RE_0LC1RB_1RB---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16649_03 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LD0LD_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RD0RD_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16649_04 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LD0LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RD0RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16649_05 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LD0LD_1LG0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RD0RD_1RG0LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16649_06 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LD0LD_1LG0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RD0RD_1RG0LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16649_07 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LD0LD_1RD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RD0RD_1LD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16649_08 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_1LF1LE_1LD0LD_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_1RF1RE_1RD0RD_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16649_09 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_1LF1LE_1LD0LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_1RF1RE_1RD0RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16649_10 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_1LF1LE_1LD0LD_1LG1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_1RF1RE_1RD0RD_1RG1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16649_11 : ~halts (TM_from_str "1RB1RB_1RC0RB_0RD---_1LE0RF_0LF0RB_1RA0LG_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16649_12 : ~halts (TM_from_str "1RB1RB_1RC0RB_0RD---_1LE0RF_0LF0RB_1RA0LG_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16649_13 : ~halts (TM_from_str "1RB1RB_1RC0RB_0RD---_1LE0RF_0LF1LA_1RA0LG_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16649_14 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD0LG_0LA0LE_1LC1LF_0RB---_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD0RG_0RA0RE_1RC1RF_0LB---_0RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
