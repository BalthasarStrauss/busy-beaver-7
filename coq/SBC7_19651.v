(* SBC7_19651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19651_00 : ~halts (TM_from_str "1RB1LE_0LC1LF_---1RD_0RE1LG_1LF1RB_0LA0RC_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_---1LD_0LE1RG_1RF1LB_0RA0LC_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19651_01 : ~halts (TM_from_str "1RB1LE_0LC1LF_0LA1RD_0RE0LB_1LC0LF_0RG---_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RF_0RA1LD_0LE0RB_1RC0RF_0LG---_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19651_02 : ~halts (TM_from_str "1RB1LE_0LC1RB_1LA0RD_1RC1LA_1LF0LG_0LC0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LB_1RA0LD_1LC1RA_1RF0RG_0RC0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19651_03 : ~halts (TM_from_str "1RB1LE_0LC1RB_1LA0RD_1RC1LD_1LF1LG_0LC0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LB_1RA0LD_1LC1RD_1RF1RG_0RC0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19651_04 : ~halts (TM_from_str "1RB1LE_0LC1RB_1LE0RD_0LE1LB_0RF0LG_1RC0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LB_1RE0LD_0RE1RB_0LF0RG_1LC0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_19651_05 : ~halts (TM_from_str "1RB1LE_0LC1RD_0LB1LA_0RE0RB_1LF1LG_1LA0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_0RB1RA_0LE0LB_1RF1RG_1RA0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19651_06 : ~halts (TM_from_str "1RB1LE_0LC1RD_0RE1LA_0RE0RB_1LF1LG_1LA0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_0LE1RA_0LE0LB_1RF1RG_1RA0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19651_07 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA0RD_1LB0RA_0LD0LF_1LG---_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_1RA0LD_1RB0LA_0RD0RF_1RG---_0LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19651_08 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA0RD_1LB0RA_0LD0LF_1LG---_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_1RA0LD_1RB0LA_0RD0RF_1RG---_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19651_09 : ~halts (TM_from_str "1RB1LE_0LC1RE_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LE_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19651_10 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE0RB_1LB---_0RG0RC_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19651_11 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE0RB_1LB1LG_0RE0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19651_12 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RC_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19651_13 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE1RA_1LB0RB_0RE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19651_14 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RD0RB_1LE0RG_0LF1RC_1RD0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
