(* SBC7_19398.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19398) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19398_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE0LC_1RC---_0RG0LE_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0RC_1LC---_0LG0RE_0RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19398_01 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE0LC_1RC1LG_0LD1RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0RC_1LC1RG_0RD1LE_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19398_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE0LC_1RC1LG_0RE0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0RC_1LC1RG_0LE0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19398_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RD0LF_1LG0RE_1RA---_0LD1LC_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LD0RF_1RG0LE_1LA---_0RD1RC_1RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19398_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RD0LF_1LG0RE_1RA---_0LD1RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LD0RF_1RG0LE_1LA---_0RD1LB_1RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19398_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LD_1RE0LC_1RA1RF_0RG0RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19398_06 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LF_1RE---_1RA1RG_1RE0LC_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19398_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LF_1RE0LA_1RA1RG_---0LC_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_19398_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RC0LB_0RE---_0RF0LA_1RG1RE_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19398_09 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD1LC_1LA0LD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19398_10 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RC0LD_1RA1LD_0RF0RG_0RA1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19398_11 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RD0LA_1RB1LD_---0RF_1RC1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19398_12 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RD0LA_1RB1LD_---0RF_1RC1RG_1RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19398_13 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RD0LA_1RB1LD_---1LF_1RC1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19398_14 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD0RA_1LE1LG_1RC1LC_0RC1RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.
