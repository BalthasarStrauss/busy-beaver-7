(* SBC7_19820.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19820) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19820_00 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RA_0RG0LA_0RF1LF_1LG0LC_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19820_01 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RA_0RG0LA_1RE0LF_0LG1LD_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19820_02 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD0LF_1LE0RG_---0LF_0LA1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19820_03 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD---_1RF1LE_0RE0LF_1LA0RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_19820_04 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD---_1RG1LA_1RF0LF_1LE0LB_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD---_1LG1RA_1LF0RF_1RE0RB_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19820_05 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD0LA_1RB1LA_0LF0LB_1LG0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD0RA_1LB1RA_0RF0RB_1RG0RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19820_06 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RA_0RC0LA_0RF---_1RC0LG_1LF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_19820_07 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD---_0LF0RA_1LF1RG_1LA0RG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD---_0RF0LA_1RF1LG_1RA0LG_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19820_08 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0LC_1RB0LC_1RF0RE_0RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19820_09 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RA_1LF0LA_0RC0RG_1LB1LB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19820_10 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RB_0RG0LA_0LF0LG_0RB---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LB_0LG0RA_0RF0RG_0LB---_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19820_11 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RB_1RF0LA_0LF0LG_0RB---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LB_1LF0RA_0RF0RG_0LB---_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19820_12 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD---_1LE0RG_1RD0LF_0LA1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19820_13 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD1RD_1LA0LF_1LD1RF_0LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD1LD_1RA0RF_1RD1LF_0RA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19820_14 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LC1RD_1LA0LF_0LG0LA_0RF1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_0RC1LD_1RA0RF_0RG0RA_0LF1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
