(* SBC7_14949.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14949) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14949_00 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1RF_1LA0RE_0RC0LC_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14949_01 : ~halts (TM_from_str "1RB0RE_1RC0RD_0LB0RG_1LE---_0LF0LA_1RD0LC_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14949_02 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD0RA_1RF0LE_1LD1RC_1RG1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14949_03 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD0RA_1RF0LE_1LD1RC_1RG1RB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14949_04 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD0RF_0LA1LA_1LB0LC_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14949_05 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD0RF_0LA1LA_1LB0LC_1RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14949_06 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD1RF_0LF1LE_1RG0LC_0RB0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_14949_07 : ~halts (TM_from_str "1RB0RE_1RC0RD_1RD0LD_0RE0LG_1LF0RA_0LC---_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [0] [0] [0;1] [0] [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14949_08 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LC1LD_1RF0LE_0LB0RD_1LG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LF_0RC1RD_1LF0RE_0RB0LD_1RG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14949_09 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LC1LD_1RF0LE_0LB0RG_1LE0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LF_0RC1RD_1LF0RE_0RB0LG_1RE0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14949_10 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LC1LD_1RF0LE_0LB0RG_1LE0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LF_0RC1RD_1LF0RE_0RB0LG_1RE0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14949_11 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LC1LD_1RF0LE_0LB0RG_1LE0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LF_0RC1RD_1LF0RE_0RB0LG_1RE0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14949_12 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LC1LD_1RF0LE_0LB1RG_1LE0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LF_0RC1RD_1LF0RE_0RB1LG_1RE0LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14949_13 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD---_1RA1LD_1RB1LC_0RG0LB_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14949_14 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD0LD_1RA1LD_0LD1LC_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
