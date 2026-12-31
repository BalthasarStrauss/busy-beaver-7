(* SBC7_17900.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17900) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17900_00 : ~halts (TM_from_str "1RB0RC_1LC0RD_0LE1RB_1LE0RA_1LF---_1LG0RG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_0RE1LB_1RE0LA_1RF---_1RG0LG_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17900_01 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA0LD_0LC1LE_0LF1LA_0LG0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA0RD_0RC1RE_0RF1RA_0RG0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17900_02 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA0LD_0LC1LE_0LF1LA_1LG0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA0RD_0RC1RE_0RF1RA_1RG0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17900_03 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA0LD_0LC1LE_0LF1LA_1LG0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA0RD_0RC1RE_0RF1RA_1RG0RA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_17900_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD0RD_1LA1LE_1LB0LD_0RA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_0RD0LD_1RA1RE_1RB0RD_0LA1LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17900_05 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RE0LD_1LB1LE_0RA0LF_1RE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_0LE0RD_1RB1RE_0LA0RF_1LE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17900_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1LC_0LE0LB_1RF1LG_0RA0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1RC_0RE0RB_1LF1RG_0LA0LD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_17900_07 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LE1LD_1RA0LC_0RF0LG_1LC1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_1RE1RD_1LA0RC_0LF0RG_1RC1LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_17900_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RD0RD_1LA1LE_1LB0LD_0RA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_1LD0LD_1RA1RE_1RB0RD_0LA1LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17900_09 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17900_10 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17900_11 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RE_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LE_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17900_12 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE0LD_0LC---_0LF0LA_1RE0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE0RD_0RC---_0RF0RA_1LE0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17900_13 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE0LD_0LC---_0LF0LA_1RE0RA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE0RD_0RC---_0RF0RA_1LE0LA_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17900_14 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE0LD_0LC---_0LF0LA_1RG0RA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE0RD_0RC---_0RF0RA_1LG0LA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
