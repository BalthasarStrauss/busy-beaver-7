(* SBC7_13462.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13462) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13462_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LE_---1RE_1RF1RB_0RC0RG_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RE_---1LE_1LF1LB_0LC0LG_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13462_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RA_1RB0LF_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LA_1LB0RF_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13462_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_0RE1RE_1RB0LF_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_0LE1LE_1LB0RF_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13462_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LG_0RE1RA_1RF0LG_1LA---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RG_0LE1LA_1LF0RG_1RA---_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13462_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0RF_1LE1LA_1LC---_1RG0RB_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0LF_1RE1RA_1RC---_1LG0LB_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13462_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0RG_1RE1LD_---1RF_1LD0RG_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13462_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LE_1RE1LD_---1RF_1LD0RG_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13462_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LG_1RE1LD_---1RF_1LD0RG_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13462_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD---_1LE0LF_1RD1LG_0RA1RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD---_1RE0RF_1LD1RG_0LA1LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_13462_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_1LE1RF_0RB---_1RF0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_13462_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_1RC1RE_1RF0RG_---0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_13462_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_1RE1RF_---1LB_1RF0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13462_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LG_1RE1LA_1LF0RD_---1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD1RG_1LE1RA_1RF0LD_---1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13462_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA---_1LE0LF_1RD1LG_0RA1RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA---_1RE0RF_1LD1RG_0LA1LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13462_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LE_0LC0RG_1LB0LF_---0LC_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA1RE_0RC0LG_1RB0RF_---0RC_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.
