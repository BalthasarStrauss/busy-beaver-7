(* SBC7_14347.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14347) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14347_00 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD0RF_0LE1RA_1LB1LC_0LA1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD0LF_0RE1LA_1RB1RC_0RA1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14347_01 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD---_0LE0RA_1RB1RF_1LF1LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD---_0RE0LA_1LB1LF_1RF1RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14347_02 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD0RG_1LE1RB_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14347_03 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0LF_0LE0RA_1RB1LC_0RE---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD0RF_0RE0LA_1LB1RC_0LE---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14347_04 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0RG_1RE0LG_0RF0RD_0LC---_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14347_05 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0RG_1RE0LG_1RF0RD_0LA---_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14347_06 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0RG_1RE0LG_1RF0RD_0LB---_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14347_07 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0RG_1RE0LG_1RF0RD_0LD---_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14347_08 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD1RE_0RC---_1LF0RA_1LC1RG_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD1LE_0LC---_1RF0LA_1RC1LG_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14347_09 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD1RF_0LE0RG_1RB0LB_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14347_10 : ~halts (TM_from_str "1RB0LG_0RC0LG_1RD1LA_1LE---_0RA1RF_0RE0LC_1RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14347_11 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0LA_1LD1RE_---1LF_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0RA_1RD1LE_---1RF_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14347_12 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0LA_1LE---_1LD1RF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0RA_1RE---_1RD1LF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14347_13 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0LA_1LE---_1LE1RF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0RA_1RE---_1RE1LF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14347_14 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0LA_1RE0LD_1LF---_0RG1LC_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0RA_1LE0RD_1RF---_0LG1RC_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.
