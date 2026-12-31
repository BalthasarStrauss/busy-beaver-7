(* SBC7_15405.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15405) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15405_00 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LA1RD_0RE0LD_1RF1RA_0RG1LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15405_01 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LD0RC_1LA0LF_1RA1LG_0RC---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RD0LC_1RA0RF_1LA1RG_0LC---_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15405_02 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LD0RC_1LA0LF_1RA1LG_0RC---_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RD0LC_1RA0RF_1LA1RG_0LC---_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15405_03 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LD0RC_1LA0LF_1RA1LG_1LA---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RD0LC_1RA0RF_1LA1RG_1RA---_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15405_04 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LD0RC_1LA0LF_1RA1LG_1LA---_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RD0LC_1RA0RF_1LA1RG_1RA---_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15405_05 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LD0RC_1LA0LF_1RA1LG_1RB---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RD0LC_1RA0RF_1LA1RG_1LB---_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15405_06 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LD0RC_1LA0LF_1RA1LG_1RB---_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RD0LC_1RA0RF_1LA1RG_1LB---_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15405_07 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LD0RC_1LA0LG_0RF---_1LC1RB_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RD0LC_1RA0RG_0LF---_1RC1LB_0LG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15405_08 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LD0RC_1LA0RG_0RF---_1LC1RB_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RD0LC_1RA0LG_0LF---_1RC1LB_0LG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011010 d1a=01 *)
Lemma sbc7_15405_09 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LE0RD_1LC1RF_0LF1RG_1RA0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15405_10 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LE1RD_1LE1RG_1RF0LD_1RB0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15405_11 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LF0LD_0RE0LA_1RF---_1LA0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RF0RD_0LE0RA_1LF---_1RA0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15405_12 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LF0LD_1LE---_0RF1RB_1LD1LG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RF0RD_1RE---_0LF1LB_1RD1RG_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15405_13 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LG1LD_1RB---_0RF1LB_1LC0RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RG1RD_1LB---_0LF1RB_1RC0LC_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15405_14 : ~halts (TM_from_str "1RB1LC_0LC0RE_0RD1RD_1LA0LD_1RF1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
