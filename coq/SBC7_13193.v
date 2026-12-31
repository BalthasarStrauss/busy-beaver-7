(* SBC7_13193.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13193) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13193_00 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_13193_01 : ~halts (TM_from_str "1RB---_0RC1RD_0LD0RF_0LE0RG_1RF1LC_0RA0RB_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_0RD0LF_0RE0LG_1LF1RC_0LA0LB_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_13193_02 : ~halts (TM_from_str "1RB---_0RC1RD_0LD0RF_0LE0RG_1RF1LC_0RA1RF_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_0RD0LF_0RE0LG_1LF1RC_0LA1LF_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13193_03 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LB_0RE1LF_1RF1RC_1LB1LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RB_0LE1RF_1LF1LC_1RB1RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13193_04 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LE_0LE1RB_0RA1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RE_0RE1LB_0LA1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13193_05 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RE_0LE---_0RF0LB_0LA1LG_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13193_06 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LD_1RB1LF_1RC0RG_0LB0LD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13193_07 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RF_1RB0LE_0LD1RC_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13193_08 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LC_0LB0RA_0LF0RE_1LG0LF_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0RC_0RB0LA_0RF0LE_1RG0RF_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13193_09 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RG_1LB1LF_1RB1LD_0LE0LA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD1LG_1RB1RF_1LB1RD_0RE0RA_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13193_10 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0LF_1RE0RA_1LC0LE_1LG1RC_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13193_11 : ~halts (TM_from_str "1RB---_0RC1RF_1LC1LD_0LE0LG_1LF0LC_1LG0RB_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RC1RD_0RE0RG_1RF0RC_1RG0LB_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13193_12 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0RA_1RB0LF_0RC1LG_0LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13193_13 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE1RG_1RB0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13193_14 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RG_0LE0LC_0RA1LF_0RD0LG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
