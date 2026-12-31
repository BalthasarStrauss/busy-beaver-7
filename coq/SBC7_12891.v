(* SBC7_12891.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12891) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12891_00 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LG_1LE1RE_0LF0RC_1LC0LA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RG_1RE1LE_0RF0LC_1RC0RA_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12891_01 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LG_1LE1RE_0LF0RC_1LC0LA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RG_1RE1LE_0RF0LC_1RC0RA_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_12891_02 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RG_1LE0LC_1LF0LG_1RC1RG_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12891_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LC1LD_0LE0LG_1LA0RF_1RB1RF_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RC1RD_0RE0RG_1RA0LF_1LB1LF_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12891_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_0LE0LE_1RA1LC_---0LD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_0RE0RE_1LA1RC_---0RD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12891_05 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_0LE0LE_1RA1LC_0LA0LD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_0RE0RE_1LA1RC_0RA0RD_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12891_06 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RC_0RE0RF_0LB1LF_0LG0LA_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LC_0LE0LF_0RB1RF_0RG0RA_1LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12891_07 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_0LD1LE_1LF1RF_0RC1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LB_0RD1RE_1RF1LF_0LC1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12891_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_0LE1LG_1LF1LE_0RC1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LB_0RE1RG_1RF1RE_0LC1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12891_09 : ~halts (TM_from_str "1RB---_0RC0LG_0LD0RG_1RE0LG_1RF0RC_1RC1LF_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12891_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE0RD_1RB1LF_0LB1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE0LD_1LB1RF_0RB1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12891_11 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE0RB_1RB1LC_0LE1RB_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE0LB_1LB1RC_0RE1LB_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12891_12 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LA_0LE0RB_1RB1RF_0LF1LC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RA_0RE0LB_1LB1LF_0RF1RC_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12891_13 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RE_0LE---_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_12891_14 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1RG_1LE0LB_0LF1LE_1RB1RC_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_0RD1LG_1RE0RB_0RF1RE_1LB1LC_1LE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
