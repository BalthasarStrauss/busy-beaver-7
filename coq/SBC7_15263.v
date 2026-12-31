(* SBC7_15263.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15263) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15263_00 : ~halts (TM_from_str "1RB1LA_1LC0LD_0RG1LD_1LE0RC_1RF1LF_0LB0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_0LG1RD_1RE0LC_1LF1RF_0RB0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F D [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15263_01 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LA1LD_1LE0RE_1RF1LG_---0RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1RA1RD_1RE0LE_1LF1RG_---0LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15263_02 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LG1LD_1LE0RE_1RF1LF_0LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1RG1RD_1RE0LE_1LF1RF_0RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15263_03 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LG1LD_1LE0RE_1RF1LF_0LB0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1RG1RD_1RE0LE_1LF1RF_0RB0LA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15263_04 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RA1LD_1LE0RE_1RF1LG_---0RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LA1RD_1RE0LE_1LF1RG_---0LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15263_05 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RA1LD_1LE0RG_1RF1LF_0LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LA1RD_1RE0LG_1LF1RF_0RB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15263_06 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RF1LD_1LE0RC_1RF1LG_---0RA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LF1RD_1RE0LC_1LF1RG_---0LA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15263_07 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RF1LD_1LE0RC_1RF1LG_---0RA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LF1RD_1RE0LC_1LF1RG_---0LA_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15263_08 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RF1LD_1LE0RG_1LF1LF_0LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LF1RD_1RE0LG_1RF1RF_0RB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15263_09 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RG1LD_1LE0RC_1RF1LF_0LB0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LG1RD_1RE0LC_1LF1RF_0RB0LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15263_10 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RG1LD_1LE0RE_0RF1LG_---1LC_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1LG1RD_1RE0LE_0LF1RG_---1RC_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15263_11 : ~halts (TM_from_str "1RB1LA_1LC0LE_---0RD_1RG1LA_0RC1LF_1RC1LA_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15263_12 : ~halts (TM_from_str "1RB1LA_1LC0LE_---1LD_1LA0LF_0RG0RF_1LG1RE_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15263_13 : ~halts (TM_from_str "1RB1LA_1LC0LE_---1LD_1RA0LB_0RE1RF_1LE1RG_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15263_14 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LG0RD_0RD1RE_1LA0RF_0LA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_0RG0LD_0LD1LE_1RA0LF_0RA1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
