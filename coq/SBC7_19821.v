(* SBC7_19821.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19821) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19821_00 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LF_1RB1LE_0LC0LA_1LG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RF_1LB1RE_0RC0RA_1RG1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19821_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LF_1RB1LE_0LG0LA_0RF1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RF_1LB1RE_0RG0RA_0LF1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19821_02 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_0LG0LA_0RF0LC_1RC0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19821_03 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_0LG0LA_0RF1LG_1RC0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19821_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_0RF0LA_0RE0LC_1RC0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19821_05 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_0RF0LA_0RE0LC_1RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19821_06 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_0RF0LA_0RE0LC_1RC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19821_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_0RF0LA_0RE0LC_1RC1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19821_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_0RG0LA_0RE0LF_1LD---_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19821_09 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_0RG0LA_0RE0LF_1LD---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19821_10 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_0RG0LA_0RE0LF_1LD---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19821_11 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_1LG0LA_0RF0LC_1RC0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19821_12 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_1LG0LA_0RF0LC_1RC0LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19821_13 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_1RB0LA_0RE0LC_0LF1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19821_14 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_1RB0LA_0RE0LC_0LG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
