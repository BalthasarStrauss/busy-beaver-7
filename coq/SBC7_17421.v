(* SBC7_17421.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17421) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17421_00 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD1LE_1LE0RG_0RB0LF_1LC---_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD1RE_1RE0LG_0LB0RF_1RC---_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_17421_01 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD1RG_1LE0RA_1LF0LD_0LA0LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD1LG_1RE0LA_1RF0RD_0RA0RC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17421_02 : ~halts (TM_from_str "1RB0RC_0LA1LB_1RD0LG_1LE0RB_0RB0LF_1LC---_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RB_1LD0RG_1RE0LB_0LB0RF_1RC---_0RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17421_03 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD1RB_1LE1RA_1LC0LF_1LB0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD1LB_1RE1LA_1RC0RF_1RB0LD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17421_04 : ~halts (TM_from_str "1RB0RC_0LC0LE_0LD1LC_1RE1LB_0RF---_0RA1RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RE_0RD1RC_1LE1RB_0LF---_0LA1LG_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_17421_05 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RF0LD_1LE1LB_0LC0LB_0RA---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_1LF0RD_1RE1RB_0RC0RB_0LA---_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17421_06 : ~halts (TM_from_str "1RB0RC_0LC1RC_1LF0RD_1RE0RB_1LF---_1LA1LG_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LC_1RF0LD_1LE0LB_1RF---_1RA1RG_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_17421_07 : ~halts (TM_from_str "1RB0RC_0LC1RD_1RF0LD_1LE0LG_0LC0LB_0RA---_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LD_1LF0RD_1RE0RG_0RC0RB_0LA---_0LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17421_08 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0RC_0LG0LD_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0LC_0RG0RD_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17421_09 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF0RC_0LG0LD_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF0LC_0RG0RD_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17421_10 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD0RF_0LE1RB_0RA1LF_0LB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD0LF_0RE1LB_0LA1RF_0RB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17421_11 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LF_1LE0RA_1LC0LE_1LE0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0RF_1RE0LA_1RC0RE_1RE0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17421_12 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF1LG_1RB0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF1RG_1LB0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17421_13 : ~halts (TM_from_str "1RB0RC_0RC1RD_1LA1RA_1LE1LA_---1LF_0LG0LB_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LD_1RA1LA_1RE1RA_---1RF_0RG0RB_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17421_14 : ~halts (TM_from_str "1RB0RC_0RC1RF_0LD0LG_1LE0LB_1RF1LC_0LF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LF_0RD0RG_1RE0RB_1LF1RC_0RF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
