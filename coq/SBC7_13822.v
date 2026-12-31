(* SBC7_13822.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13822) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13822_00 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LA0LD_0RB1LA_1RF1RG_1RA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13822_01 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LA0LD_0RC---_0LF0RG_1RG0LC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RA0RD_0LC---_0RF0LG_1LG0RC_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13822_02 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LA0RD_1LA0LG_1LD0RF_1RE1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RA0LD_1RA0RG_1RD0LF_1LE1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13822_03 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LA1LD_1RB---_0LF0RG_1RG0LC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RA1RD_1LB---_0RF0LG_1LG0RC_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13822_04 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LA1RD_1LB1RG_1RF0LB_0RD---_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RA1LD_1RB1LG_1LF0RB_0LD---_0RG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C E [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13822_05 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LE0RD_0RC1LF_0LF1LG_1RC---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RE0LD_0LC1RF_0RF1RG_1LC---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13822_06 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LE0RD_1RC1RA_0RE1LF_1LG---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RE0LD_1LC1LA_0LE1RF_1RG---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13822_07 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LE0RD_1RC1RA_1LG0LF_0RC---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RE0LD_1LC1LA_1RG0RF_0LC---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13822_08 : ~halts (TM_from_str "1RB0LE_0LC0RE_1LE0RD_1RC1RA_1LG1LF_1LG---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1RE0LD_1LC1LA_1RG1RF_1RG---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13822_09 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RD0RC_1LE0RB_0RC0LF_0LG0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C E [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13822_10 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RD0RC_1LE0RB_0RC0LF_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C E [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13822_11 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RD0RC_1LE0RB_0RC0LF_0LG1RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C E [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13822_12 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1LD_0LC1LE_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13822_13 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1LD_0RA1RG_0RF---_1LB1RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13822_14 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1RD_0LA---_0RF0RD_1LB1RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
