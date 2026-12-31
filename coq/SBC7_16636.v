(* SBC7_16636.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16636) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=010011 d1a=- *)
Lemma sbc7_16636_00 : ~halts (TM_from_str "1RB1RB_0RC1RE_1RD0RA_1LE0LG_0LF1LD_1LA0LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1LD0LA_1RE0RG_0RF1RD_1RA0RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_16636_01 : ~halts (TM_from_str "1RB1RB_0RC1RE_1RD0RA_1LE0LG_0LF1LD_1LA0LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1LD0LA_1RE0RG_0RF1RD_1RA0RC_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16636_02 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0LE0LF_1LA0LC_0RB0LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0RE0RF_1RA0RC_0LB0RG_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16636_03 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LC1LD_0LE0LG_1LA0LC_0RB0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RC1RD_0RE0RG_1RA0RC_0LB0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16636_04 : ~halts (TM_from_str "1RB1RB_0RC1RG_1LD1RF_0LE0RB_1RB0LB_0RD1LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16636_05 : ~halts (TM_from_str "1RB1RB_1LA0RC_0LD0RG_1RE0LE_0RF0LE_1LC1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16636_06 : ~halts (TM_from_str "1RB1RB_1LA0RC_0LD0RG_1RE0LE_0RF0LE_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16636_07 : ~halts (TM_from_str "1RB1RB_1LA0RC_0LD0RG_1RE0LE_0RF1LC_1LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16636_08 : ~halts (TM_from_str "1RB1RB_1LA0RC_0LD0RG_1RE0LE_0RF1LC_1LC1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16636_09 : ~halts (TM_from_str "1RB1RB_1LA0RC_0LD0RG_1RE0LE_0RF1LC_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16636_10 : ~halts (TM_from_str "1RB1RB_1LA0RC_0LD0RG_1RE0LE_0RF1RC_1LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16636_11 : ~halts (TM_from_str "1RB1RB_1LA0RC_0LD0RG_1RE0LE_0RF1RC_1LC1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16636_12 : ~halts (TM_from_str "1RB1RB_1LA0RC_0LD0RG_1RE0LE_0RF1RC_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_16636_13 : ~halts (TM_from_str "1RB1RB_1LA0RC_0RD0RG_1RE0LE_0LF0RA_1LD1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16636_14 : ~halts (TM_from_str "1RB1RB_1LA0RC_0RD1RC_1LD1LE_1LB0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA0LC_0LD1LC_1RD1RE_1RB0RF_1RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
