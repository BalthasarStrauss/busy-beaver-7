(* SBC7_19023.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19023) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19023_00 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LD1LC_1RA0LF_0RD0LE_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RC_1RD1RC_1LA0RF_0LD0RE_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19023_01 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RE1LD_0LC1RB_0RF1LG_1LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_19023_02 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LD0LC_1RE1LG_0RF---_0RB1RA_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19023_03 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LD1RB_1RE1LC_0RF1LG_1LC1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19023_04 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LD0RD_1LA1RE_0RC0LF_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_1RD0LD_1RA1LE_0LC0RF_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19023_05 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LD0RD_1LA1RE_0RC0LF_1LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_1RD0LD_1RA1LE_0LC0RF_1RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19023_06 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LF0RD_1LA1RE_0RC0LB_1LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_1RF0LD_1RA1LE_0LC0RB_1RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19023_07 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LF0RD_1LA1RE_0RC0LB_1LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_1RF0LD_1RA1LE_0LC0RB_1RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19023_08 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RA0LD_1LB1RE_0RC0RF_1RE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19023_09 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RD0LD_1LB0RE_0RC0RF_1RE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_19023_10 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RF0LD_1LA0LG_1RC1LF_1LB1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LF0RD_1RA0RG_1LC1RF_1RB1LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [0;1;1;1] [0;0;1;1] [1;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_19023_11 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RF0LD_1LA1LG_1RC1LF_1LB1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LF0RD_1RA1RG_1LC1RF_1RB1LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [0;1;1;1] [0;0;1;1] [1;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_19023_12 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RG0LD_1LA0LD_1RC1LF_1LB---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LG0RD_1RA0RD_1LC1RF_1RB---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_19023_13 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RG0LD_1LA0LG_1RC1LF_1LB---_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LG0RD_1RA0RG_1LC1RF_1RB---_1RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [0;1;1;1] [0;0;1;1] [1;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1001 d1a=1001 *)
Lemma sbc7_19023_14 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RG0LD_1LA1LA_1RC1LF_1LB0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LG0RD_1RA1RA_1LC1RF_1RB0LE_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B D [1] [1] [0;1] [1] [1;0;1;1] [1;0;0;1] [0;1;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.
