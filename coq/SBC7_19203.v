(* SBC7_19203.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19203) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19203_00 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE0LA_0LF0LF_1RC0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19203_01 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE0LA_1RD0LF_1RC0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19203_02 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE0LA_1RG0LF_1RC0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19203_03 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE1RC_1RD0LF_1LE0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_19203_04 : ~halts (TM_from_str "1RB0RG_0RC0RC_0LD1LF_1RE0RB_0RF---_0LG1RA_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A C [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19203_05 : ~halts (TM_from_str "1RB0RG_0RC0RC_1LD1LF_0LE0LD_1RF1LC_0RA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LC_1RD1RF_0RE0RD_1LF1RC_0LA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19203_06 : ~halts (TM_from_str "1RB0RG_0RC0RC_1LD1LF_0LE0LD_1RF1LC_0RA---_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LC_1RD1RF_0RE0RD_1LF1RC_0LA---_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19203_07 : ~halts (TM_from_str "1RB0RG_0RC0RC_1LD1LF_0LE0LD_1RF1LC_0RA---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LC_1RD1RF_0RE0RD_1LF1RC_0LA---_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19203_08 : ~halts (TM_from_str "1RB0RG_0RC0RC_1LD1RA_0LE0LD_0LF0RD_1LB1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LC_1RD1LA_0RE0RD_0RF0LD_1RB1RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19203_09 : ~halts (TM_from_str "1RB0RG_0RC0RC_1LD1RA_0LE0LD_1RB0LF_1LB1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LC_1RD1LA_0RE0RD_1LB0RF_1RB1RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19203_10 : ~halts (TM_from_str "1RB0RG_0RC0RC_1RD0LE_1RE0RF_1LC1LB_1RA---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19203_11 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LB0LD_1LE0RE_1RF0LC_0RC0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19203_12 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0RD_0LE1RA_1RB0LF_1LD0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19203_13 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0RD_0LE1RA_1RB0LF_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_19203_14 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0RG_1LE0RA_1LG0LF_0LE---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD0LG_1RE0LA_1RG0RF_0RE---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.
