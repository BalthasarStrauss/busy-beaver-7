(* SBC7_19383.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19383) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_19383_00 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD1LG_0LG1LE_0RB0LF_1LA---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD1RG_0RG1RE_0LB0RF_1RA---_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19383_01 : ~halts (TM_from_str "1RB1LB_1RC0RD_0LB---_1LE1RA_1LF0LE_1RB0LG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_0RB---_1RE1LA_1RF0RE_1LB0RG_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19383_02 : ~halts (TM_from_str "1RB1LB_1RC0RD_0LB---_1LE1RA_1LF0LE_1RB0LG_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_0RB---_1RE1LA_1RF0RE_1LB0RG_1LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19383_03 : ~halts (TM_from_str "1RB1LB_1RC0RD_0RD---_0RE1RB_1LE1LF_0LG0LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_0LD---_0LE1LB_1RE1RF_0RG0RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19383_04 : ~halts (TM_from_str "1RB1LB_1RC0RD_0RD---_0RE1RB_1LE1LF_0LG0LF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_0LD---_0LE1LB_1RE1RF_0RG0RF_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19383_05 : ~halts (TM_from_str "1RB1LB_1RC0RD_0RD---_0RE1RB_1LE1LF_0LG0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_0LD---_0LE1LB_1RE1RF_0RG0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19383_06 : ~halts (TM_from_str "1RB1LB_1RC0RD_0RD---_0RE1RB_1LE1LF_0LG0RE_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_0LD---_0LE1LB_1RE1RF_0RG0LE_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_19383_07 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LC_1RB1LE_0LF0LC_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RC_1LB1RE_0RF0RC_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19383_08 : ~halts (TM_from_str "1RB1LB_1RC0RE_0RD0LD_1LE1RG_0LF0RC_1RC1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19383_09 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RA_---0LE_1LF1LB_1RC0LG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19383_10 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RG_---0LE_1LB1LA_0LA0LC_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19383_11 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RG_---0LE_1LB1LA_0LA0LC_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19383_12 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RG_0LA1RE_---0RC_0RC0LC_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19383_13 : ~halts (TM_from_str "1RB1LB_1RC0RF_1RD0LD_1RE1LE_1LA1RG_1LC0RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=111001 d1=111111 d1a=11 *)
Lemma sbc7_19383_14 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0LF_0RA1LE_1LA1LC_---0LE_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD0RF_0LA1RE_1RA1RC_---0RE_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;0] [1] [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;0;0;1] 15000%N. Qed.
