(* SBC7_16811.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16811) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16811_00 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RD0LC_1LE1RB_1LC1RF_---0RD_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16811_01 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RD0LD_0RE0LD_1LB1RF_0RB1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16811_02 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RD1LD_0RE0LG_0RF0LE_1RA0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16811_03 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RG1LD_0LE0RA_1LF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LG_1LG1RD_0RE0LA_1RF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16811_04 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LE_0LB---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16811_05 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RC1RD_1RE0RF_0LB0RG_1RA0RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16811_06 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RC1RD_1RE0RF_0LB0RG_1RA0RC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16811_07 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RC1RD_1RE0RG_1RF0LB_0LE---_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16811_08 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF0LD_1LE0RC_1LC0LG_0RA0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RB_1LF0RD_1RE0LC_1RC0RG_0LA0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_16811_09 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF1LD_1LE0RG_0RB0LB_0RA---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RB_1LF1RD_1RE0LG_0LB0RB_0LA---_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_16811_10 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF1LD_1LE1RE_0LC0LG_0RA---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RB_1LF1RD_1RE1LE_0RC0RG_0LA---_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16811_11 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF1RD_0RE0RF_1LB0LE_1RA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16811_12 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF1RD_0RE0RG_1LB0LE_1RA---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16811_13 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RF1RD_1RE0RF_0LB0RG_1RA0RC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16811_14 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RG1RD_0RE0RG_1RF0LE_0LB---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
