(* SBC7_17742.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17742) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17742_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RE_1LA1LD_0RA0LE_0LD0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LE_1RA1RD_0LA0RE_0RD0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17742_01 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RE_1LA1LD_0RB1RB_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LE_1RA1RD_0LB1LB_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17742_02 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RE_1LA1LD_0RB1RB_0LD0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LE_1RA1RD_0LB1LB_0RD0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17742_03 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1LB_1RB1LE_0RA0LD_0LG---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1RB_1LB1RE_0LA0RD_0RG---_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17742_04 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD1LD_1LE0LA_0LA1LE_1RG0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD1RD_1RE0RA_0RA1RE_1LG0RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E A [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_17742_05 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_0RA1LE_1LA1LC_0LE0RC_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_0LA1RE_1RA1RC_0RE0LC_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_17742_06 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_1RA1LE_1LA1LC_0LE0LE_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_1LA1RE_1RA1RC_0RE0RE_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17742_07 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LA_1RE0RA_1LB---_1RB1LG_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RA_1LE0LA_1RB---_1LB1RG_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [1] [1] [1;0;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_17742_08 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LD1RF_1LE0LD_0LA1LG_0LF0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RC_1RD1LF_1RE0RD_0RA1RG_0RF0LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17742_09 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LE0LE_1LA1LC_0LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17742_10 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RC_1RB1LE_0RA0LD_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1LC_1LB1RE_0LA0RD_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17742_11 : ~halts (TM_from_str "1RB0LG_0LC0LF_1LE0RD_1RC1LD_0LA1LF_1LB1RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_1RE0LD_1LC1RD_0RA1RF_1RB1LE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17742_12 : ~halts (TM_from_str "1RB0LG_0LC0LG_1LD0RB_1RE1LF_---0RF_1LC1RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RG_1RD0LB_1LE1RF_---0LF_1RC1LA_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17742_13 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LA0RD_1RE0LB_0LF0RA_1LG1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LA_1RA0LD_1LE0RB_0RF0LA_1RG1RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17742_14 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_0RE1LA_1RF---_1LG1LA_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_0LE1RA_1LF---_1RG1RA_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.
