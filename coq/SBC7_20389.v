(* SBC7_20389.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20389) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_20389_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_0LE0LD_1RF0RA_0LE0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_0RE0RD_1LF0LA_0RE0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_20389_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_0LE0LD_1RF0RA_0LE0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_0RE0RD_1LF0LA_0RE0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_20389_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_0LE0LD_1RF0RA_0LE0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_0RE0RD_1LF0LA_0RE0LC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_20389_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LE0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RE0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_20389_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LE1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RE1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_20389_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_0LE0LF_1RF0RA_0LE0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_0RE0RF_1LF0LA_0RE0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_20389_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_0LE0LF_1RF0RA_0LE0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_0RE0RF_1LF0LA_0RE0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20389_07 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_1RB0LE_1LC1RF_0LG1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RG1RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110010 d1=111111 d1a=- *)
Lemma sbc7_20389_08 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LD_1RA0LF_1LF0RF_0LB0RD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RD_1LA0RF_1RF0LF_0RB0LD_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B F [1] [0] [0;1;1] [0] [1;1;0;0;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_20389_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1LC_1RB0LG_---1RF_1RA0LC_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1RC_1LB0RG_---1LF_1LA0RC_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20389_10 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LF0LD_0RE---_0LC1LA_1RE1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RF0RD_0LE---_0RC1RA_1LE1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20389_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LF0LD_0RE---_0LC1LA_1RG1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RF0RD_0LE---_0RC1RA_1LG1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_20389_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_0LE1RF_1RD1LC_0RG---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20389_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_0RB1LA_1RF---_0LG0RD_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20389_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_0RB1LA_1RF---_0LG0RD_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
