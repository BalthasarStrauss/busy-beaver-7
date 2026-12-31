(* SBC7_19529.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19529) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19529_00 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19529_01 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19529_02 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19529_03 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG0RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_19529_04 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_19529_05 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG1RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19529_06 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD1LD_0LE0LG_1RF0LC_0RB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD1RD_0RE0RG_1LF0RC_0LB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C G [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19529_07 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD1LD_0LE0LG_1RF0LC_0RB0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD1RD_0RE0RG_1LF0RC_0LB0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C G [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_19529_08 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LF0LD_1LA0RE_0RB1RD_0LG---_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RF0RD_1RA0LE_0LB1LD_0RG---_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A G [0] [0] [0] [0] [0;1;1;0] [0;1;1;1] [1;0;0;0] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19529_09 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LG0LD_1LA0RC_0RF---_0RA1RC_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RG0RD_1RA0LC_0LF---_0LA1LC_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19529_10 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LG0LD_1LA0RC_0RF---_1RA1RC_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RG0RD_1RA0LC_0LF---_1LA1LC_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19529_11 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LG0LD_1LA1LA_0RF---_0RA1RC_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RG0RD_1RA1RA_0LF---_0LA1LC_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19529_12 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LG0LD_1LA1LA_0RF---_0RA1RC_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RG0RD_1RA1RA_0LF---_0LA1LC_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19529_13 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LG0LD_1LA1LA_0RF---_0RA1RC_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RG0RD_1RA1RA_0LF---_0LA1LC_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19529_14 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RA0LD_1LA1RF_1RD0RE_0RC0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
