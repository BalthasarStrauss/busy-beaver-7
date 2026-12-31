(* SBC7_14227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14227_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA1RG_1RB0RE_1LD0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA1LG_1LB0LE_1RD0LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14227_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE1LD_1LA---_1RB1LA_1LA1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE1RD_1RA---_1LB1RA_1RA1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14227_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE1LD_1LA---_1RB1LE_1LA1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE1RD_1RA---_1LB1RE_1RA1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14227_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE1LD_1LA---_1RF0LD_0RG0RE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE1RD_1RA---_1LF0RD_0LG0LE_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14227_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE1LD_1LA---_1RG0LD_1LC0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE1RD_1RA---_1LG0RD_1RC0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14227_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE1LD_1LE---_1RB1LA_1LE1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE1RD_1RE---_1LB1RA_1RE1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14227_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RF0LD_1LA1LG_1RB0RE_1LD0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LF0RD_1RA1RG_1LB0LE_1RD0RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14227_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RA_0LC0RB_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LA_0RC0LB_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14227_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RC_0LC0RA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LC_0RC0LA_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14227_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA---_1RB0RE_0LC1LC_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG0RD_1RA---_1LB0LE_0RC1RC_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14227_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA0LF_1RD---_0RB1RC_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14227_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA0LF_1RD---_1LA1RC_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14227_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1LA0LF_1RD---_1LA1RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14227_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG0LD_1RE1RB_0LA0RC_1LD---_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14227_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RG1LD_1LA---_1RB1LA_1LA1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LG1RD_1RA---_1LB1RA_1RA1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
