(* SBC7_19769.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19769) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19769_00 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_0RB0RE_0LF1LF_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_0LB0LE_0RF1RF_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=011101 d1a=01 *)
Lemma sbc7_19769_01 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RE0LD_1RC1RB_1LF0RD_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0LE0RD_1LC1LB_1RF0LD_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=101010 d1a=1 *)
Lemma sbc7_19769_02 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RE0RD_1LB0LE_1LF0RG_0LG---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0LE0LD_1RB0RE_1RF0LG_0RG---_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19769_03 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RA0LD_1RE0LD_0LF0RG_---1LD_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19769_04 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_0LA1RF_0LD0LD_0RG---_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19769_05 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_0LA1RF_0LD0RA_0RG---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19769_06 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_0LA1RF_0LD0RA_0RG---_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19769_07 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_0LA1RF_1RA0LD_0RG---_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_19769_08 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1LC_1LA0LE_0LF0RA_1LB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_1LD1RC_1RA0RE_0RF0LA_1RB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19769_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_---1RB_0RE1RD_1LF1LG_1LA0LA_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_---1LB_0LE1LD_1RF1RG_1RA0RA_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19769_10 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LA_0RB1LA_0LB0LF_1LG0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RA_0LB1RA_0RB0RF_1RG0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19769_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LA_0RB1LA_0LG0LF_1LD0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RA_0LB1RA_0RG0RF_1RD0RC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19769_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1LD_0RB1LA_0LB0LF_---0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1RD_0LB1RA_0RB0RF_---0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19769_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_1LC0RE_1LF0RC_0LG---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_1RC0LE_1RF0LC_0RG---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19769_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_1LC0RE_1LF0RC_0LG---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_1RC0LE_1RF0LC_0RG---_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
