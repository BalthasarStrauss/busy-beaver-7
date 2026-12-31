(* SBC7_13706.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13706) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13706_00 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RF1RD_0RE0LC_1LC1RA_1RG1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13706_01 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_0LE1LF_0RA0LC_0LG---_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_0RE1RF_0LA0RC_0RG---_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13706_02 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_0RE1LG_1LF0RF_0LC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_0LE1RG_1RF0LF_0RC0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13706_03 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_0RE1RF_0LB1LB_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_0LE1LF_0RB1RB_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13706_04 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC0RE_0LF0LG_1RE0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC0LE_0RF0RG_1LE0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13706_05 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LE0RF_0LG---_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RE0LF_0RG---_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13706_06 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LE0RF_0RG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RE0LF_0LG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13706_07 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LE0RF_1LG---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RE0LF_1RG---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13706_08 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LE1RF_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RE1LF_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13706_09 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LE1RF_0LG---_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RE1LF_0RG---_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13706_10 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LE1RF_1LF0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RE1LF_1RF0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13706_11 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LF0RE_0RA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RF0LE_0LA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13706_12 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LF0RG_0RA0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RF0LG_0LA0LE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13706_13 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LF0RG_0RA0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RF0LG_0LA0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13706_14 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1LC1RE_0LF0RG_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1RC1LE_0RF0LG_0LA0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
