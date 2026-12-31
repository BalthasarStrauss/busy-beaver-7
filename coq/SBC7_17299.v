(* SBC7_17299.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17299) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17299_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1LC---_0LF0RG_1RF1LA_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17299_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1LC1RF_0LF0RB_1RA---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17299_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1LC1RF_0LF0RD_1RA---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17299_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1LC1RF_0LF0RG_1RA---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17299_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1LC1RF_1LF0RB_1RA---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17299_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1LC1RF_1LF0RD_1RA---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17299_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_1LC1RF_1LF0RG_1RA---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17299_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RB0LD_1LE1RF_1RB0LF_1LD0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LB0RD_1RE1LF_1LB0RF_1RD0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17299_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RD0LD_1LE1LF_1LB0LG_1RB---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LD0RD_1RE1RF_1RB0RG_1LB---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17299_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_1LE0RC_0LC0LE_1LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF0RD_1RE0LC_0RC0RE_1RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17299_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_1LE0RC_0LC0LE_1LA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF0RD_1RE0LC_0RC0RE_1RA0LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17299_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_1LE0RC_0LC0LE_1LA0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF0RD_1RE0LC_0RC0RE_1RA0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17299_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_0RE0LF_1LF0LB_1LG---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA0RD_0LE0RF_1RF0RB_1RG---_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17299_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA1LD_1RE---_0RC0LF_1LG1LF_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA1RD_1LE---_0LC0RF_1RG1RF_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17299_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA1LD_1RE---_1RA0LF_1LG1LF_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA1RD_1LE---_1LA0RF_1RG1RF_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
