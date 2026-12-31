(* SBC7_19401.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19401) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19401_00 : ~halts (TM_from_str "1RB1LC_0LC---_1RF0LD_1LE0RG_0RA0LA_1RD0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19401_01 : ~halts (TM_from_str "1RB1LC_0LC---_1RF0LD_1LE0RG_0RA0LA_1RD0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19401_02 : ~halts (TM_from_str "1RB1LC_0LC---_1RF0LD_1LE0RG_0RA0LA_1RD1RF_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19401_03 : ~halts (TM_from_str "1RB1LC_0LC---_1RF0LD_1LE0RG_0RA0LA_1RD1RF_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19401_04 : ~halts (TM_from_str "1RB1LC_0LC---_1RF0LD_1LE0RG_1RF0LA_1RD0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [0] [0;1] [0] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19401_05 : ~halts (TM_from_str "1RB1LC_0LC---_1RF0LD_1LE0RG_1RF0LA_1RD1RF_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19401_06 : ~halts (TM_from_str "1RB1LC_0LC0LA_1LE0RD_0LE1RF_1RF0LG_0RC1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RA_1RE0LD_0RE1LF_1LF0RG_0LC1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19401_07 : ~halts (TM_from_str "1RB1LC_0LC0LD_1RB0RD_1RE0RF_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RD_1LB0LD_1LE0LF_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19401_08 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LE0RD_1LC0RF_1RA0LA_1RB0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19401_09 : ~halts (TM_from_str "1RB1LC_0LC0LF_0LE0RD_1LC0RG_1RA0LA_1RE0RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19401_10 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE0RD_1RC1LD_1RA1LF_1LB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE0LD_1LC1RD_1LA1RF_1RB0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19401_11 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE0RD_1RC1LD_1RA1LF_1LB1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE0LD_1LC1RD_1LA1RF_1RB1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19401_12 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LE1RD_0RC1LF_0LA0RB_0LG0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RF_1RE1LD_0LC1RF_0RA0LB_0RG0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19401_13 : ~halts (TM_from_str "1RB1LC_0LC0LG_1LD0RD_0LE1RF_1RF1RG_0RC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RG_1RD0LD_0RE1LF_1LF1LG_0LC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19401_14 : ~halts (TM_from_str "1RB1LC_0LC0RB_0RE0LD_1LA---_0RF0LB_1LG0RG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LB_0LE0RD_1RA---_0LF0RB_1RG0LG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
