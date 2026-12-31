(* SBC7_18711.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18711) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18711_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RB1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18711_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG1RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18711_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_0RB1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18711_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_0RG1RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18711_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RD1LD_1LE1LG_1RB1LA_1LE0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LD1RD_1RE1RG_1LB1RA_1RE0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18711_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RD1LD_1LE1LG_1RB1LA_1LE0LC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LD1RD_1RE1RG_1LB1RA_1RE0RC_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18711_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RF0LD_1RE0LA_0RA1RC_0RG1LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18711_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RF0LD_1RE0LA_0RA1RC_0RG1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18711_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RF0LD_1RE0LA_0RA1RG_0RB1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18711_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RF0LD_1RE0LA_0RA1RG_0RB1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18711_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RF1LD_1LE1LG_1RB1LA_1LE0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LF1RD_1RE1RG_1LB1RA_1RE0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18711_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC1LC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC1RC_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18711_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LE0RA_0RA0LD_1LC---_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18711_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1RE0LA_0RA1RC_0RB1RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18711_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1RE0LC_0LA0RC_1LD---_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.
