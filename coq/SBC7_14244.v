(* SBC7_14244.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14244) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_14244_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LF0RD_0LE0RE_0LB---_0LG0LC_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RF0LD_0RE0LE_0RB---_0RG0RC_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_14244_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LF0RD_0LE0RE_0LB---_1LA0LC_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RF0LD_0RE0LE_0RB---_1RA0RC_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14244_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LF1LD_1LE1LA_0LB---_1RC0LD_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RF1RD_1RE1RA_0RB---_1LC0RD_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14244_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA0LD_0LE1LG_1LB0RE_---0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1LA0RD_0RE1RG_1RB0LE_---0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14244_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14244_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14244_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA1RD_0RG1RE_1LA---_1LA0LD_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_14244_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC0LD_1LE1LC_1RA1LA_---1RG_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14244_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD0LB_0LC1RE_1RF1RA_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14244_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD0LB_1RB1RE_1RF1RA_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14244_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD0LB_1RB1RE_1RF1RA_0RC0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14244_11 : ~halts (TM_from_str "1RB0LF_1LC1LA_---0RD_0LA1RE_1LA1RB_1LG0RG_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_---0LD_0RA1LE_1RA1LB_1RG0LG_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14244_12 : ~halts (TM_from_str "1RB0LF_1LC1LA_0RE0LD_0RE0RG_1LA1RF_1RC0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_14244_13 : ~halts (TM_from_str "1RB0LF_1LC1LA_1LA0LD_0LE1LE_1RA0RG_---1RG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111010 d1=101010 d1a=1 *)
Lemma sbc7_14244_14 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RE0LD_0LB0RC_0RA1RC_0LG1LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C E [0] [1] [0;0;1] [1] [1;1;1;0;1;0] [1;0;1;0;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.
