(* SBC7_20306.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20306) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20306_00 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE0LD_0LC---_0LF0LA_0RG0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_1RE0RD_0RC---_0RF0RA_0LG0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20306_01 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE0LD_0LC---_0LF0LA_0RG0RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_1RE0RD_0RC---_0RF0RA_0LG0LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20306_02 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1RD_1RE1LB_0RA0LF_0LB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [0] [0] [0;0;1;0] [1;0;1;0] [0;1;1;0] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20306_03 : ~halts (TM_from_str "1RB1RF_1LC0LD_---1LA_1RE1LD_1RA1LB_0RA0RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20306_04 : ~halts (TM_from_str "1RB1RF_1LC0LD_0LE1RB_0RA1LC_1LD0RD_1RG---_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20306_05 : ~halts (TM_from_str "1RB1RF_1LC0LD_0LG1LD_1LE0RC_1LF0RD_0LB0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_0RG1RD_1RE0LC_1RF0LD_0RB0LA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [1] [0;0] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20306_06 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LA1LD_1LE0RE_1RF1LG_---0RA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RA1RD_1RE0LE_1LF1RG_---0LA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20306_07 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LA1LD_1LE0RE_1RF1LG_---0RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RA1RD_1RE0LE_1LF1RG_---0LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20306_08 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LA1LD_1LE0RE_1RF1LG_---0RA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RA1RD_1RE0LE_1LF1RG_---0LA_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20306_09 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD1LD_1LE0LF_1RF1LG_1LF0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RD1RD_1RE0RF_1LF1RG_1RF0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20306_10 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LG1LD_1LE0RC_1LF0RD_0LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RG1RD_1RE0LC_1RF0LD_0RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [1] [0;0] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20306_11 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RD1LD_0LE0RE_1LF1LG_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1LD1RD_0RE0LE_1RF1RG_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20306_12 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RE1RB_1LC1LD_1LD1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20306_13 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RF1LD_0LE0RE_1LF1LG_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1LF1RD_0RE0LE_1RF1RG_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20306_14 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RF1LD_0LE1RE_1LF1LG_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1LF1RD_0RE1LE_1RF1RG_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.
