(* SBC7_15652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15652_00 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1LE_1LC0RB_1RF0LE_1RG0LA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15652_01 : ~halts (TM_from_str "1RB1LC_1RC0LA_0LD1RE_1LE0RE_0RF0RG_1LC1RB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15652_02 : ~halts (TM_from_str "1RB1LC_1RC0LA_0LD1RG_1LE0RE_0RF1LE_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15652_03 : ~halts (TM_from_str "1RB1LC_1RC0LA_1LD0LG_1RE1LA_0LF0RE_0RD1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RA_1RD0RG_1LE1RA_0RF0LE_0LD1LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15652_04 : ~halts (TM_from_str "1RB1LC_1RC0LB_0LD1RE_---0LE_0LA1LF_1LB0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RB_0RD1LE_---0RE_0RA1RF_1RB0LG_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_15652_05 : ~halts (TM_from_str "1RB1LC_1RC0LC_0LD0LG_0LA0RE_1RF---_1RD1RB_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RC_0RD0RG_0RA0LE_1LF---_1LD1LB_1RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A C [1] [0] [1;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15652_06 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0LE_1LE1RD_0LB1RF_---0RG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15652_07 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0LE_1LE1RF_0LB---_0RG---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15652_08 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0LE_1LE1RF_0LB---_1LD0RG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15652_09 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0LE_1LE1RF_0LB---_1LF1RG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15652_10 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0LE_1LE1RF_0LB1RG_1LE---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15652_11 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0LF_1LE1RD_0LB1RG_0LB---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15652_12 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1LF_1LE1RB_0LB0RG_0LB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15652_13 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1LF_1LE1RB_0LB0RG_0LD0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15652_14 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1LF_1LE1RB_0LB0RG_0RB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
