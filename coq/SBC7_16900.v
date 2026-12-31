(* SBC7_16900.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16900) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16900_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_1LG1LF_1LD0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16900_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0LE_1RC0LC_1LD1RF_0RA0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16900_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0LE_1RC0LC_1LD1RF_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16900_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_1RC0LE_0RF1LE_1RE0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16900_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_1RC0LE_1LG1LF_1LD---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16900_05 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_1RC0LE_1LG1LF_1LD---_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_16900_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RE_0LE0LA_1RA0LF_1LD0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16900_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RF_1LG0LE_1RA1LB_0RA---_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LF_1RG0RE_1LA1RB_0LA---_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16900_08 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RF_1LG0LE_1RA1LB_0RA---_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LF_1RG0RE_1LA1RB_0LA---_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16900_09 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RF_1LG0LE_1RA1LB_0RA---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LF_1RG0RE_1LA1RB_0LA---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16900_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1LE_1RC0LC_0RD1RF_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16900_11 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1LE_1RC0LC_0RD1RF_0RC0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16900_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1LE_1RC0LC_0RD1RF_1LG0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16900_13 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1LE_1RF0LC_1LD---_1LD0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16900_14 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RD_0RB0LE_1LA0LF_0RE1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
