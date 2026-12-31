(* SBC7_14724.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14724) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14724_00 : ~halts (TM_from_str "1RB0RD_0LC0RG_0LD1LC_1RE0RF_1RF1RA_0LE1RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14724_01 : ~halts (TM_from_str "1RB0RD_0LC0RG_0RE0LD_1RE0LF_1LA0RF_0RG---_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14724_02 : ~halts (TM_from_str "1RB0RD_0LC0RG_0RF0RD_0LE---_1RC0LG_1LD1RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14724_03 : ~halts (TM_from_str "1RB0RD_0LC0RG_1LE0RD_1LB---_1RF0LC_1RA0RA_0RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14724_04 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RA1LC_1RE1LB_1RC0RF_0RA0LE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001110 d1=001111 d1a=- *)
Lemma sbc7_14724_05 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RA1LD_0LE0LF_0RC---_0LA1LA_1LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LG_1LA1RD_0RE0RF_0LC---_0RA1RA_1RG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A A [1] [0] [0;1;1] [0] [0;0;1;1;1;0] [0;0;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14724_06 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RE1LD_0LC0RE_0RF1LA_1LD1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14724_07 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RF1LD_1LE1RA_0LC0RF_1RA0RC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C A B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14724_08 : ~halts (TM_from_str "1RB0RD_0LC1LA_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RA_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14724_09 : ~halts (TM_from_str "1RB0RD_0LC1LA_0RF0LD_0LE1LG_1RC1LB_1LD1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RA_0LF0RD_0RE1RG_1LC1RB_1RD1RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14724_10 : ~halts (TM_from_str "1RB0RD_0LC1LA_0RF0LD_0LE1LG_1RC1LB_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RA_0LF0RD_0RE1RG_1LC1RB_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14724_11 : ~halts (TM_from_str "1RB0RD_0LC1LA_0RG0LD_0LE1LF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RA_0LG0RD_0RE1RF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14724_12 : ~halts (TM_from_str "1RB0RD_0LC1LA_1RA1LB_1LB1RE_0RF0LC_1LC0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14724_13 : ~halts (TM_from_str "1RB0RD_0LC1LA_1RE1LD_0LE0RB_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RA_1LE1RD_0RE0LB_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14724_14 : ~halts (TM_from_str "1RB0RD_0LC1LB_0RD1LA_0LE1RD_1RF1LF_0RA0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RB_0LD1RA_0RE1LD_1LF1RF_0LA0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
