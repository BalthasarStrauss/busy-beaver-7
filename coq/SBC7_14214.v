(* SBC7_14214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14214_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RD_0RF0RA_1LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LD_0LF0LA_1RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14214_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RD_0RF0RA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LD_0LF0LA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14214_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RD_0RF0RA_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LD_0LF0LA_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14214_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RD_0RF0RA_1LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LD_0LF0LA_1RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14214_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0RE1RG_---1LB_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0LE1LG_---1RB_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14214_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1LE0RD_0RE1RB_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_1RE0LD_0LE1LB_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14214_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1LE1RD_0RF0RG_1LC0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_1RE1LD_0LF0LG_1RC0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14214_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1LE1RG_0RF---_1LC0LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_1RE1LG_0LF---_1RC0RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_14214_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1RE---_0RG1RB_0LE0RA_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_1LE---_0LG1LB_0RE0LA_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14214_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LD_0RE1LD_0LB0RA_1LG1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RD_0LE1RD_0RB0LA_1RG1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C A [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14214_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RC_0LE0LA_1RC0LG_0RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0LC_0RE0RA_1LC0RG_0LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14214_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RC_0LE0LA_1RC0LG_1LB1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0LC_0RE0RA_1LC0RG_1RB1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14214_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RC_0LE0RC_1RC0LG_0RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0LC_0RE0LC_1LC0RG_0LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14214_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LA_0RE1LA_1LB0RA_1LG0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RA_0LE1RA_1RB0LA_1RG0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14214_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LA_0RE1LA_1LB0RA_1LG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RA_0LE1RA_1RB0LA_1RG0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
