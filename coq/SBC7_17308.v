(* SBC7_17308.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17308) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17308_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RG0LD_0LE---_0LF0RD_1RC0LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17308_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RG0LD_0LE---_0LF0RD_1RC1LC_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17308_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RG0LD_0LE---_0LF0RD_1RC1LC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17308_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RG0LD_0LE---_1RD0LF_1RC0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17308_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RG0LD_0LE---_1RD0LF_1RC1LC_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17308_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RG0LD_0LE---_1RD0LF_1RC1LC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_17308_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA0LD_0LC1RB_0RF0LB_1RA---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_17308_07 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA0LD_0LC1RB_0RF1RG_1RA---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17308_08 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17308_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA0RD_0RE0LE_1LC1RF_0RC1RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17308_10 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA1LD_0LC0RA_1RF1LF_0LD0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RA1RD_0RC0LA_1LF1RF_0RD0RD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17308_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_0RB0LE_1LC1LF_1LA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_0LB0RE_1RC1RF_1RA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17308_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_1RE1LB_0RA1RF_0RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17308_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LE0LD_0LC0LG_0RF0LA_1RB1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RE0RD_0RC0RG_0LF0RA_1LB1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17308_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LE1RD_0LE1LD_1RF0LB_1RA0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RE1LD_0RE1RD_1LF0RB_1LA0LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
