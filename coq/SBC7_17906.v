(* SBC7_17906.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17906) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17906_00 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LA1LD_0LA0RD_0LA1LF_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RE_1RA1RD_0RA0LD_0RA1RF_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17906_01 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LA1LD_0LA0RD_0LA1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RE_1RA1RD_0RA0LD_0RA1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17906_02 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD0RE_1LE1LG_1RC1LB_1LD0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RF_1LD0LE_1RE1RG_1LC1RB_1RD0RF_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F A [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_17906_03 : ~halts (TM_from_str "1RB0RC_1RC0RC_0LD1RF_1LA1LE_1LG0LD_1RG---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LC_0RD1LF_1RA1RE_1RG0RD_1LG---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17906_04 : ~halts (TM_from_str "1RB0RC_1RC0RD_0RD---_0RE1RB_1LE1LF_0LG0LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LD_0LD---_0LE1LB_1RE1RF_0RG0RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_17906_05 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD1RA_0RG0LE_---0LF_1RA1LG_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD1LA_0LG0RE_---0RF_1LA1RG_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [1] [0] [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_17906_06 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD1RG_0RF0LE_1LA0LD_1LC0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD1LG_0LF0RE_1RA0RD_1RC0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17906_07 : ~halts (TM_from_str "1RB0RC_1RC1LC_1RD0LE_1LC0RB_1LF0LE_1LD1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RC_1LD0RE_1RC0LB_1RF0RE_1RD1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17906_08 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD0LG_1LE1LF_0LB0RC_0LA---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RD_0LD0RG_1RE1RF_0RB0LC_0RA---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17906_09 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD0LE_1LE1LG_0LB0RB_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RF_0LD0RE_1RE1RG_0RB0LB_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17906_10 : ~halts (TM_from_str "1RB0RD_0LC---_1LD1LC_1RE0LA_1LC0RF_1RA0RG_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RD1RC_1LE0RA_1RC0LF_1LA0LG_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_17906_11 : ~halts (TM_from_str "1RB0RD_0LC0LA_1RC1LD_0LB0RE_1RD1RF_1LC0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RA_1LC1RD_0RB0LE_1LD1LF_1RC0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B D [0] [0] [0] [0] [1;0;0] [1;1;0] [0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_17906_12 : ~halts (TM_from_str "1RB0RD_0LC0LA_1RC1LD_0LB0RE_1RD1RF_1LC1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RA_1LC1RD_0RB0LE_1LD1LF_1RC1LG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B D [0] [0] [0] [0] [1;0;0] [1;1;0] [0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17906_13 : ~halts (TM_from_str "1RB0RD_0LC0LG_1LD1LC_1RE0LB_1LC0RF_0RD1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RG_1RD1RC_1LE0RB_1RC0LF_0LD1LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17906_14 : ~halts (TM_from_str "1RB0RD_0LC0LG_1LD1LC_1RE0LB_1LC0RF_0RD1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RG_1RD1RC_1LE0RB_1RC0LF_0LD1LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.
