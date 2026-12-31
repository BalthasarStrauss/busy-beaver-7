(* SBC7_13582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13582_00 : ~halts (TM_from_str "1RB0LC_1RC1LG_0LD0RD_0RF1RE_0RF---_1LG1RB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13582_01 : ~halts (TM_from_str "1RB0LC_1RC1LG_0LD0RE_0RF1RE_0RF---_1LG1RB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13582_02 : ~halts (TM_from_str "1RB0LC_1RC1LG_0LD1LE_0LB0RE_1RF0LD_1LB1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RG_0RD1RE_0RB0LE_1LF0RD_1RB1LC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13582_03 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD---_1LA0RE_0RA0RF_1RD1RE_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13582_04 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD0RF_1LE0LD_0LA0LG_1RB1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RG_1RD0LF_1RE0RD_0RA0RG_1LB1RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13582_05 : ~halts (TM_from_str "1RB0LC_1RC1LG_1RD0RA_0LE---_1RF1LE_1RC0RB_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13582_06 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD0RB_1RE0LE_0LF1RG_1RA1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13582_07 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD0RB_1RE0LF_1LD---_0LG1RE_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13582_08 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD0RB_1RE0LF_1LD---_0LG1RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13582_09 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD0RB_1RE0LG_0RF1RB_1RG---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=11010 d1=11110 d1a=- *)
Lemma sbc7_13582_10 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RF_0LB0LE_0RA1LE_1LG1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [1;1;0;1;0] [1;1;1;1;0] [0;1;1;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=11010 d1=11110 d1a=- *)
Lemma sbc7_13582_11 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RF_0LB0LE_0RA1LE_1RB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [1;1;0;1;0] [1;1;1;1;0] [0;1;1;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=11010 d1=11110 d1a=- *)
Lemma sbc7_13582_12 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RF_1LF0LE_0RA1LE_0LE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [1;1;0;1;0] [1;1;1;1;0] [0;1;1;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_13582_13 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RF_1RC0LE_1LC0LD_1LA0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LF_1LC0RE_1RC0RD_1RA0LG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_13582_14 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RG_0LF0LE_1LC0LD_0RB---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LG_0RF0RE_1RC0RD_0LB---_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.
