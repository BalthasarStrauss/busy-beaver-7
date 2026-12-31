(* SBC7_14772.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14772) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14772_00 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LE0RA_0RB---_1RF0LF_0RG1LC_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14772_01 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LE0RA_0RB---_1RF0LF_0RG1LC_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F B [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14772_02 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LE0RD_0LC0RB_1LF---_1RG0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_0RE0LD_0RC0LB_1RF---_1LG0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14772_03 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_1RE---_1RF1RE_0RC0RG_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14772_04 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_1RE---_1RF1RE_0RC1RG_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14772_05 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_1RE---_1RF1RE_0RC1RG_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14772_06 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_1RE---_1RF1RE_0RC1RG_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14772_07 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_1RE---_1RF1RE_0RC1RG_1LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14772_08 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_1RE---_1RF1RE_1LF1RG_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_14772_09 : ~halts (TM_from_str "1RB0RD_1LC1LG_1LD0LB_1RE1RF_0RB0RD_0LA1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_1RD0RB_1LE1LF_0LB0LD_0RA1RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C A [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14772_10 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_0LE0RF_1RF0RC_1RG---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14772_11 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_1RE0RG_1RG0RF_1LA---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14772_12 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_1RE0RG_1RG1RF_1LG---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14772_13 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RB0RA_1LE1RC_0LF0LE_0LB---_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LB0LA_1RE1LC_0RF0RE_0RB---_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [0] [0] [0;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_14772_14 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RB0RA_1LE1RC_1LF0LE_1LB---_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LB0LA_1RE1LC_1RF0RE_1RB---_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [0;1;1;1] 15000%N. Qed.
