(* SBC7_18913.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18913) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18913_00 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LD0RD_1LF1RE_0RC0LB_1RA0RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1RD0LD_1RF1LE_0LC0RB_1LA0LE_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18913_01 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RE0LD_1LB1LE_0RA0LF_---1RE_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LE0RD_1RB1RE_0LA0RF_---1LE_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18913_02 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RE0LD_1LB1LE_0RA0LF_---1RE_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LE0RD_1RB1RE_0LA0RF_---1LE_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18913_03 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RE0LD_1LB1LF_0RA0RD_0RA---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LE0RD_1RB1RF_0LA0LD_0LA---_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18913_04 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RE0LD_1LB1RF_1LB0RD_0LA0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LE0RD_1RB1LF_1RB0LD_0RA0LC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18913_05 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RE0LD_1LB1RF_1LB0RD_0LA1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LE0RD_1RB1LF_1RB0LD_0RA1LF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18913_06 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0RA_1LC0LG_0LB1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0LA_1RC0RG_0RB1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18913_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0RA_1LC0LG_0LE1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0LA_1RC0RG_0RE1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18913_08 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0RA_1LC1LG_0LB1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0LA_1RC1RG_0RB1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18913_09 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0RA_1LC1LG_0LE1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0LA_1RC1RG_0RE1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18913_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0RA_1LC1LG_0LG1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0LA_1RC1RG_0RG1RA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18913_11 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0RB_0LC0LE_1LA0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0LB_0RC0RE_1RA0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18913_12 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0RC_0LC0LE_1LA0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0LC_0RC0RE_1RA0LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18913_13 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0RC_0LC0LE_1LA1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0LC_0RC0RE_1RA1LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18913_14 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0RC_0LC0LG_1LA0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0LC_0RC0RG_1RA0RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
