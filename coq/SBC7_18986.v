(* SBC7_18986.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18986) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18986_00 : ~halts (TM_from_str "1RB0RE_0LC---_1RF0LD_0RE0LF_1LB0RF_0RG1LA_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18986_01 : ~halts (TM_from_str "1RB0RE_0LC---_1RF1LD_1LE1LG_0LC1RF_0RD0LG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1LF1RD_1RE1RG_0RC1LF_0LD0RG_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18986_02 : ~halts (TM_from_str "1RB0RE_0LC0LA_0LE0RD_1LB---_1RF0RD_1RF0RG_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18986_03 : ~halts (TM_from_str "1RB0RE_0LC0LA_1LD1RD_1RE0LC_0LF0LB_1RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18986_04 : ~halts (TM_from_str "1RB0RE_0LC0LA_1RB0LD_1RE0LE_0RF1RA_1RG---_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18986_05 : ~halts (TM_from_str "1RB0RE_0LC0LA_1RB0LD_1RE0LE_0RF1RC_1RG---_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10001 d1=10011 d1a=- *)
Lemma sbc7_18986_06 : ~halts (TM_from_str "1RB0RE_0LC0LB_0RD1LB_1LE---_1LF0RD_1RG0LC_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [1;0;0;0;1] [1;0;0;1;1] [0;1;1;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10001 d1=10011 d1a=- *)
Lemma sbc7_18986_07 : ~halts (TM_from_str "1RB0RE_0LC0LB_0RD1LB_1LE---_1LF0RD_1RG0RC_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [1;0;0;0;1] [1;0;0;1;1] [0;1;1;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18986_08 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RF1LD_1LE1LG_0LC1RF_0RD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RB_1LF1RD_1RE1RG_0RC1LF_0LD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18986_09 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RD1RA_0RG0RF_---1RA_1LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18986_10 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RD1RA_1RF0RD_0RG1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18986_11 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RD1RA_1RF0RF_0RG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18986_12 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RD1RA_1RF0RF_0RG1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18986_13 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RD1RA_1RF0RF_0RG1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18986_14 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RD1RA_1RF0RF_0RG1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
