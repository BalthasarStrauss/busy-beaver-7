(* SBC7_13079.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13079) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13079_00 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RG_0LE0LC_0RA1LF_0RD1LB_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13079_01 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_0LE0LG_1RA1LF_0LD0LA_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_0RE0RG_1LA1RF_0RD0RA_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_13079_02 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RE_0LE1LB_1RA0LF_1LD1LD_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13079_03 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0LG_1RE0LA_1LB0RF_0RE1LG_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1RD0RG_1LE0RA_1RB0LF_0LE1RG_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13079_04 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RE_0LE1RG_0RF0RA_1RC0RF_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13079_05 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RE_1RE0LC_0RF0RA_0RG0LC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13079_06 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RF_1RE0LC_1LF0RA_0RG---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13079_07 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LG_0RE0LF_1LF0RF_0LC1LD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1LD1RG_0LE0RF_1RF0LF_0RC1RD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13079_08 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LG_0RE0LF_1LF1LC_0LC0RC_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1LD1RG_0LE0RF_1RF1RC_0RC0LC_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13079_09 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1RF_0LE0RA_1LC0RD_0RG1LB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13079_10 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1RF_0LE0RA_1LC0RD_0RG1LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13079_11 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1RF_0LE0RA_1RD1LC_0RG1LB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13079_12 : ~halts (TM_from_str "1RB---_1LB0RC_0LD0RC_1RE1LG_0RF0LC_1LC0LA_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_0RD0LC_1LE1RG_0LF0RC_1RC0RA_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13079_13 : ~halts (TM_from_str "1RB---_1LB1LC_0RD0LE_1LE0RE_0LF0RE_1RC1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_0LD0RE_1RE0LE_0RF0LE_1LC1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13079_14 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LF_1RB1RE_0LF0LB_1LG0RC_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LD0RF_1LB1LE_0RF0RB_1RG0LC_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
