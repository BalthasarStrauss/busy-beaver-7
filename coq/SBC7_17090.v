(* SBC7_17090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17090_00 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RE0LD_1LA---_0LF0LG_0LC0RA_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1LE0RD_1RA---_0RF0RG_0RC0LA_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17090_01 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RE0LD_1LA---_0LF1LF_0LC0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1LE0RD_1RA---_0RF1RF_0RC0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17090_02 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RE0LD_1LA---_0LF1LG_0LC0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1LE0RD_1RA---_0RF1RG_0RC0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17090_03 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RE0LD_1LA---_0LF1LG_0LC0RA_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1LE0RD_1RA---_0RF1RG_0RC0LA_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17090_04 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RE0LD_1LA---_0LF1LG_0LC0RG_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1LE0RD_1RA---_0RF1RG_0RC0LG_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17090_05 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RE0LD_1LA0RG_0LF1LD_0LC0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1LE0RD_1RA0LG_0RF1RD_0RC0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17090_06 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RE0LD_1LA1LE_0LF1LG_0LC0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1LE0RD_1RA1RE_0RF1RG_0RC0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17090_07 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RE0LD_1LA1RF_1LD1LF_---0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1LE0RD_1RA1LF_1RD1RF_---0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17090_08 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RF0LD_1LA1LC_0RF1RG_1RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17090_09 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17090_10 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17090_11 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17090_12 : ~halts (TM_from_str "1RB1RE_1LC1RE_1RG0LD_1LA---_0LF1LG_0LC0RA_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_1LG0RD_1RA---_0RF1RG_0RC0LA_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17090_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LA1RD_0RB0LC_0LE0LD_0RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17090_14 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LD1LD_1RA0LB_1LA1RD_0RG---_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.
