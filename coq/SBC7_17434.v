(* SBC7_17434.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17434) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17434_00 : ~halts (TM_from_str "1RB1LB_1LC0LG_0RC0RD_0RE1RD_1LF1LB_1LA---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0LC0LD_0LE1LD_1RF1RB_1RA---_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17434_01 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD0LC_1LA0LG_1RA1LF_0LE0RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1RD0RC_1RA0RG_1LA1RF_0RE0LF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17434_02 : ~halts (TM_from_str "1RB1LB_1RC1LA_0RD0LF_0RE---_1LF0RG_0LG0LC_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RA_0LD0RF_0LE---_1RF0LG_0RG0RC_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17434_03 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1LG_0LA1RE_0RF0LC_1RC---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD1RG_0RA1LE_0LF0RC_1LC---_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17434_04 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LD_0LE0RF_1RC0LA_0RB1RG_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RD_0RE0LF_1LC0RA_0LB1LG_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17434_05 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LF_1RE1RD_1LB0RD_0LG1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RF_1LE1LD_1RB0LD_0RG1RE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17434_06 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1LG0RE_0LF1LB_0RG1LA_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1RG0LE_0RF1RB_0LG1RA_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17434_07 : ~halts (TM_from_str "1RB1LC_0LA0LE_0RD---_1LG0RE_0LF1LB_0RG1LF_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_0LD---_1RG0LE_0RF1RB_0LG1RF_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17434_08 : ~halts (TM_from_str "1RB1LC_0LA0LE_1LD---_1RE1LG_0RF1RF_0RB0LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RE_1RD---_1LE1RG_0LF1LF_0LB0RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_17434_09 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0RE_0RC1RD_1LG1LF_0RD---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD0LE_0LC1LD_1RG1RF_0LD---_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B G [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17434_10 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD0LA_0LE0LG_0RF0LD_1LA1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD0RA_0RE0RG_0LF0RD_1RA1LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [0] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17434_11 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0LD_1LA0LB_---1RF_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0RD_1RA0RB_---1LF_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17434_12 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0LD_1LA0LB_1LG1RF_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0RD_1RA0RB_1RG1LF_0LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17434_13 : ~halts (TM_from_str "1RB1LC_0LA1RC_0RD0RB_1LF1LE_1RA---_0LG0LF_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LC_0LD0LB_1RF1RE_1LA---_0RG0RF_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17434_14 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LD_0RE0LE_1RC1LF_0LG---_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RD_0LE0RE_1LC1RF_0RG---_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
