(* SBC7_16554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16554_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RF0LD_1LA0RF_1RD---_0RB0LD_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16554_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RF0LD_1LA0RF_1RD---_0RB0LD_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16554_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RG0LD_1LA---_0RF0LC_1RB0LB_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0LG0RD_1RA---_0LF0RC_1LB0RB_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16554_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RB---_0RF1RB_0LA1RG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LB---_0LF1LB_0RA1LG_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16554_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RB---_0RF1RB_0LB1RB_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LB---_0LF1LB_0RB1LB_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16554_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RB---_0RF1RB_1LB1LC_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LB---_0LF1LB_1RB1RC_0RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16554_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RB---_0RF1RB_1LB1RB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LB---_0LF1LB_1RB1LB_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16554_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RB---_0RF1RB_1LB1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LB---_0LF1LB_1RB1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16554_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RB---_1LF1RB_0LF1RD_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LB---_1RF1LB_0RF1LD_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16554_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RB---_1RF1RB_0LC1LB_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LB---_1LF1LB_0RC1RB_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16554_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RB1RF_0LA1RB_0RB---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LB1LF_0RA1LB_0LB---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16554_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RB1RF_0LA1RB_0RG---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LB1LF_0RA1LB_0LG---_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16554_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_1LA---_0RF1LB_0LA0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_1RA---_0LF1RB_0RA0LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16554_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_1LA---_0RF1LE_1LB1RG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_1RA---_0LF1RE_1RB1LG_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_16554_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_0LC0RD_0RF---_1RC1RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_0RC0LD_0LF---_1LC1LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [1] [1;0;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.
