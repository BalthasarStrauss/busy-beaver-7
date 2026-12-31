(* SBC7_20384.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20384) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20384_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_1RE0LE_1LF0RA_1LD1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_1LE0RE_1RF0LA_1RD1LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A D F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20384_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE1RD_1RB0RE_1RC0LF_1LE1RC_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20384_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF0RD_---1LE_1LC0LB_1RB1RD_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF0LD_---1RE_1RC0RB_1LB1LD_1LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20384_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_0LE1RB_1RC1RB_1RB---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20384_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_0LE1RD_1RC1RB_1RB---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20384_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_0RE1RB_0LB---_1RE1RA_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20384_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_1LE0RC_0LC0LE_0RA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_1RE0LC_0RC0RE_0LA0LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20384_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_1LE0RC_0LC0LE_0RA0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_1RE0LC_0RC0RE_0LA0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20384_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_1LE0RC_0LC0LE_0RA1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_1RE0LC_0RC0RE_0LA1LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20384_09 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1RD_---1LE_0RA1LF_1LA0LC_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1LD_---1RE_0LA1RF_1RA0RC_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20384_10 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1RD_1LE0LC_0RA1LF_1LA0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1LD_1RE0RC_0LA1RF_1RA0RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20384_11 : ~halts (TM_from_str "1RB1RG_1LC0RB_0RA0LD_0LE1LC_1RF1RB_0RB---_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20384_12 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0LD_0RE---_1RF1LB_0RB1LA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0RE0RD_0LE---_1LF1RB_0LB1RA_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20384_13 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0LD_1LC0LB_0RF0RE_1RA1LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20384_14 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0LD_1LC0LD_0RF0RA_1RA---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
