(* SBC7_14570.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14570) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_14570_00 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LD0RA_0LE0LB_1LF1LD_0LG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LD_0RD0LA_0RE0RB_1RF1RD_0RG0LF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14570_01 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LE0RD_1RB1RE_0LF1RG_1RA1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14570_02 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LE0RD_1RB1RE_0LF1RG_1RD1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14570_03 : ~halts (TM_from_str "1RB0RB_1LC0RD_0RF0LD_1RA0LE_1LC0RG_1LG1RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14570_04 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LA1LC_0RE1LE_0LF1RA_1LG1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14570_05 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LE1RB_1RC1RF_0LA0LE_0RG0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14570_06 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LE1RB_1RC1RF_0LA0LE_1RG0RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_14570_07 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LF0LD_1RE0LB_1RB0RG_1LA1LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E F [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14570_08 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LF1LA_---0LE_1LB0RF_1RG1RB_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14570_09 : ~halts (TM_from_str "1RB0RB_1LC0RD_1RB1LD_1RE0LG_1RA1RF_---0RE_1LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14570_10 : ~halts (TM_from_str "1RB0RB_1LC0RD_1RG0LD_0RE1RF_1LF1RC_0LC---_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14570_11 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LD1RA_0RA1LE_0LA1LF_0LG---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_0RD1LA_0LA1RE_0RA1RF_0RG---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14570_12 : ~halts (TM_from_str "1RB0RB_1LC0RE_0RB0LD_1LB1LF_0LD1RA_0LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_0LB0RD_1RB1RF_0RD1LA_0RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14570_13 : ~halts (TM_from_str "1RB0RB_1LC0RE_0RB0LD_1RE0LE_0RF0RG_0LA1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14570_14 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA1RA_0LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA1LA_0RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
