(* SBC7_17193.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17193) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17193_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG0LD_1LE0LB_1RA1LG_0LC---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17193_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG0LD_1RE0LB_1RA1LG_0LC---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17193_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LG1LD_1LE0LB_1RA0RC_---1RG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17193_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1LA---_0LC1LF_0LG1LB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1RA---_0RC1RF_0RG1RB_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17193_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1LA---_0LC1LF_0LG1LB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1RA---_0RC1RF_0RG1RB_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17193_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1RA0LG_1LD---_0RD0RG_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17193_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RC1LD_1LA---_1RB0RF_1RB1LG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0LC1RD_1RA---_1LB0LF_1LB1RG_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17193_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0LD_1LC1LF_1RG0RF_0LE0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17193_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0RD_---0RB_1RG0LC_0RE1LF_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17193_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA0RD_---1LB_1RD1RF_1LG0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17193_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LA1LD_1LB---_1LF0RE_0LG0LF_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1RA1RD_1RB---_1RF0LE_0RG0RF_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17193_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LC0LD_1LE0RG_1RF1RE_0RD1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17193_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD1LB_1RB0LE_1LG0RA_---0LB_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD1RB_1LB0RE_1RG0LA_---0RB_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17193_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_0LB1RB_0RA1RD_0LC0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_17193_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_0LB1RB_0RA1RD_0LC0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
