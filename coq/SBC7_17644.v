(* SBC7_17644.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17644) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17644_00 : ~halts (TM_from_str "1RB0LC_0RC0LD_0RD0RA_1LE0RF_1LF---_0LG1RB_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_0LD0LA_1RE0LF_1RF---_0RG1LB_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_17644_01 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LB1RD_1RE0LE_0RF0LA_1LC0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RB1LD_1LE0RE_0LF0RA_1RC0RB_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_17644_02 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LB1RD_1RE0LE_0RF0LA_1LC1LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RB1LD_1LE0RE_0LF0RA_1RC1RB_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17644_03 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LB0RD_1LE0RE_0LF1LC_1LA---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RB0LD_1RE0LE_0RF1RC_1RA---_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17644_04 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LB0RD_1LE0RE_0LF1LC_1LA---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RB0LD_1RE0LE_0RF1RC_1RA---_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17644_05 : ~halts (TM_from_str "1RB0LC_1LA0LC_0LD0RF_1LE0RE_0RF0LG_1RD1LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RC_0RD0LF_1RE0LE_0LF0RG_1LD1RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17644_06 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF0RA_1RB0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_0LF0LA_1LB0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_17644_07 : ~halts (TM_from_str "1RB0LC_1LA0LE_1LD1RE_0LB---_0RF1LF_0RG0LE_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_1RD1LE_0RB---_0LF1RF_0LG0RE_1RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B A [0] [0] [1;0;0] [0] [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17644_08 : ~halts (TM_from_str "1RB0LC_1LA0RA_0RD1LE_1RC---_1LF1RE_0LG1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LA_0LD1RE_1LC---_1RF1LE_0RG1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17644_09 : ~halts (TM_from_str "1RB0LC_1LA0RC_1LD0RD_1RE0LF_---0RA_1LB0LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1RD0LD_1LE0RF_---0LA_1RB0RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17644_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD---_0RE0RE_1RF0LE_1LG0RD_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD---_0LE0LE_1LF0RE_1RG0LD_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G C [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17644_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LF_0RE1LA_1LE1LA_0LG0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD1RF_0LE1RA_1RE1RA_0RG0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17644_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LF_0RE1LA_1LE1LA_1LG0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD1RF_0LE1RA_1RE1RA_1RG0LA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17644_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1RE_0RC---_1LF1LG_1LA0LG_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD1LE_0LC---_1RF1RG_1RA0RG_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17644_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LF_1LA1RF_1LC0RD_0LG1LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RF_1RA1LF_1RC0LD_0RG1RE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
