(* SBC7_15107.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15107) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_15107_00 : ~halts (TM_from_str "1RB0RG_0LC1LD_0RA1LA_1LE0RE_0LF1LD_1RC0LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_0LA1RA_1RE0LE_0RF1RD_1LC0RB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B D [1] [0] [1;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_15107_01 : ~halts (TM_from_str "1RB0RG_0LC1LD_0RA1LA_1RB1LE_0LF1LD_1RC0LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_0LA1RA_1LB1RE_0RF1RD_1LC0RB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B D [1] [0] [1;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_15107_02 : ~halts (TM_from_str "1RB0RG_0LC1LD_0RA1LA_1RE1LE_0LF1LD_1RC0LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_0LA1RA_1LE1RE_0RF1RD_1LC0RB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B D [1] [0] [1;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15107_03 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RA1LD_1RE0LF_---0RC_0LA0RD_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_1LA1RD_1LE0RF_---0LC_0RA0LD_1RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15107_04 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RE1LA_---0LE_0RF0LB_1LB0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_1LE1RA_---0RE_0LF0RB_1RB0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15107_05 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RE1LA_---0LE_0RF0LB_1LB0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_1LE1RA_---0RE_0LF0RB_1RB0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15107_06 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RE1LA_---0LE_0RF0LB_1LG0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_1LE1RA_---0RE_0LF0RB_1RG0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15107_07 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RE1LA_---0LE_0RF0LB_1LG0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_1LE1RA_---0RE_0LF0RB_1RG0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15107_08 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RE1LA_---0LE_0RF0LB_1LG0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_1LE1RA_---0RE_0LF0RB_1RG0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15107_09 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RE1LA_---0LE_0RF0LB_1LG0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_1LE1RA_---0RE_0LF0RB_1RG0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_15107_10 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RF1LA_1RA1LE_0RF0LB_0RA1LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_1LF1RA_1LA1RE_0LF0RB_0LA1RB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_15107_11 : ~halts (TM_from_str "1RB0RG_0LC1LE_0RF1LD_1LE---_0LB1LF_1RA0LC_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RE_0LF1RD_1RE---_0RB1RF_1LA0RC_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15107_12 : ~halts (TM_from_str "1RB0RG_0LC1LE_0RG0LD_0LE---_1RF1LB_0RB1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RE_0LG0RD_0RE---_1LF1RB_0LB1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15107_13 : ~halts (TM_from_str "1RB0RG_0LC1LE_1RA1LD_0RE1RF_0RA0LF_1LC0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15107_14 : ~halts (TM_from_str "1RB0RG_0LC1LE_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RE_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
