(* SBC7_15833.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15833) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15833_00 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1LE_0RF0LA_1LF0RD_1RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1RE_0LF0RA_1RF0LD_1LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15833_01 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1RC_---0RE_1RF0LF_0LC0RG_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15833_02 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RB_1LE0LC_0LF0RA_1RA---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15833_03 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RB_1LE0LC_0LF0RA_1RA---_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15833_04 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15833_05 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15833_06 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15833_07 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RF_1RE0LD_0LA0RB_0RE1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15833_08 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD1RG_1LE0LF_---0LA_0LC0RA_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15833_09 : ~halts (TM_from_str "1RB1LE_0LB0RC_0RD0LB_1LE0RE_0LF0LG_1LA0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_0LD0RB_1RE0LE_0RF0RG_1RA0RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15833_10 : ~halts (TM_from_str "1RB1LE_0LB0RC_0RD0LB_1LE0RE_0LF1LG_1LA0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_0LD0RB_1RE0LE_0RF1RG_1RA0RF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15833_11 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0LD0LA_1RG0LE_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD---_1RA0LF_0RD0RA_1LG0RE_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15833_12 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0LD0LG_1RG0LE_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD---_1RA0LF_0RD0RG_1LG0RE_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15833_13 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0LD0LG_1RG0LE_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD---_1RA0LF_0RD0RG_1LG0RE_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15833_14 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_1LA0RF_0LD0RE_1RG0LE_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD---_1RA0LF_0RD0LE_1LG0RE_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
