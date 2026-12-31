(* SBC7_15331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15331_00 : ~halts (TM_from_str "1RB1LB_0LC0RD_1RD0LD_0RE0RG_1LF1RC_0RA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15331_01 : ~halts (TM_from_str "1RB1LB_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15331_02 : ~halts (TM_from_str "1RB1LB_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15331_03 : ~halts (TM_from_str "1RB1LB_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_15331_04 : ~halts (TM_from_str "1RB1LB_0LC0RD_1RD1LA_0RE0LE_1LF1RG_0LA---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15331_05 : ~halts (TM_from_str "1RB1LB_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15331_06 : ~halts (TM_from_str "1RB1LB_0LC0RD_1RD1LB_0RE1RG_1LG1RF_0RB0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15331_07 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LE0RD_1RE1RG_1RF1RG_1LG---_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_15331_08 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LE1RD_0RB---_1RG0LF_1LG1LD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RE1LD_0LB---_1LG0RF_1RG1RD_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15331_09 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LE1RD_1LE1RB_0RD1LF_0LG---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RE1LD_1RE1LB_0LD1RF_0RG---_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F B [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15331_10 : ~halts (TM_from_str "1RB1LB_0LC0RE_0RG0LD_1LA---_1RF1RB_1LC0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0LG0RD_1RA---_1LF1LB_1RC0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15331_11 : ~halts (TM_from_str "1RB1LB_0LC0RE_0RG1LD_1LA1LF_1RD1RF_1LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0LG1RD_1RA1RF_1LD1LF_1RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15331_12 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF0RG_1LG1RB_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF0LG_1RG1LB_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15331_13 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1LE_1LG1RB_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1RE_1RG1LB_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15331_14 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1LE_1LG1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1RE_1RG1LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
