(* SBC7_15058.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15058) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15058_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RE1LD_0LE0LC_0RB1RA_0RD0LE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15058_01 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RE1LD_0LE0LC_0RB1RA_0RD0LF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15058_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RE1LD_0LE0LC_0RB1RA_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15058_03 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RE1LD_0LE0LC_0RB1RA_0RD1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15058_04 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RE1LD_0LE0LC_0RB1RA_0RD1RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15058_05 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RF0LD_0LE1RD_1RC1LG_1RB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15058_06 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RF0RD_1RF1LE_0LF0LD_0RB1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15058_07 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RG0LD_1LE---_1RA0LF_0LC0RA_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1LG0RD_1RE---_1LA0RF_0RC0LA_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15058_08 : ~halts (TM_from_str "1RB0RF_1RC---_0LD0LA_1RF1LE_0LF1LB_0RG0LC_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0RD0RA_1LF1RE_0RF1RB_0LG0RC_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15058_09 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0LC_1LE1LG_0LF0LC_0LA0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD0RC_1RE1RG_0RF0RC_0RA0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15058_10 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0LE_1LE1LF_0LF0RB_0LA1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD0RE_1RE1RF_0RF0LB_0RA1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15058_11 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0RA_1LE1LG_0LF0LE_0LA0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD0LA_1RE1RG_0RF0RE_0RA0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15058_12 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0RD_1LE1LG_0LF0LE_0LA0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD0LD_1RE1RG_0RF0RE_0RA0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15058_13 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0RD_1LE1LG_1LF0LE_0LA0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD0LD_1RE1RG_1RF0RE_0RA0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15058_14 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0RE_1LE1RF_0LF1RA_1RC0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
