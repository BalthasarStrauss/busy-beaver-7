(* SBC7_16687.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16687) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16687_00 : ~halts (TM_from_str "1RB1RC_0LC0LF_0RD0LC_1LE1RF_1LA0RG_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16687_01 : ~halts (TM_from_str "1RB1RC_0LC0LF_1LF1RD_0RE---_1LF1RA_0LA0RG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16687_02 : ~halts (TM_from_str "1RB1RC_0LC0LF_1LF1RD_0RE---_1LF1RA_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16687_03 : ~halts (TM_from_str "1RB1RC_0LC0LF_1LG0RD_1RE0RD_1LB1LA_1LE0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_1RG0LD_1LE0LD_1RB1RA_1RE0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16687_04 : ~halts (TM_from_str "1RB1RC_0LC0LF_1LG0RD_1RE1RB_1LB1LA_1LE0LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_1RG0LD_1LE1LB_1RB1RA_1RE0RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16687_05 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RF_1LB1LF_0RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16687_06 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RF_1LB1LF_0RA1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16687_07 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RF_1LB1RC_0RA1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16687_08 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RG_1LB1LF_0RA0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_16687_09 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RE1LD_1LB0LC_0RA0RG_---0LC_1LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_1LE1RD_1RB0RC_0LA0LG_---0RC_1RG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_16687_10 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RF1LD_1RE0LB_1RA1RF_0RE1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_16687_11 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RG1LD_1RE0LB_1RA1RF_0RE1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16687_12 : ~halts (TM_from_str "1RB1RC_0LC0LG_0LF1RD_0RE0LB_1LC0RC_1RB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RG_0RF1LD_0LE0RB_1RC0LC_1LB1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16687_13 : ~halts (TM_from_str "1RB1RC_0LC0LG_1LE0RD_1RC0RA_1LF1LC_1RC0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RG_1RE0LD_1LC0LA_1RF1RC_1LC0RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16687_14 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RD1LB_0RE0RF_1LB1LF_0RA---_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.
