(* SBC7_17814.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17814) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17814_00 : ~halts (TM_from_str "1RB---_1LC1LE_1LG1LD_1LA0LG_1RF0RE_0RB1RE_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RG1RD_1RA0RG_1LF0LE_0LB1LE_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17814_01 : ~halts (TM_from_str "1RB---_1LC1LG_1LE0RD_---1RC_0LA1RF_1LB1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RE0LD_---1LC_0RA1LF_1RB1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17814_02 : ~halts (TM_from_str "1RB---_1LC1LG_1RF0LD_0LE0RE_0RC0LB_1LE0RD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LF0RD_0RE0LE_0LC0RB_1RE0LD_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17814_03 : ~halts (TM_from_str "1RB---_1LC1RA_0LE1RD_0LG0RB_1RB0LF_1RE1LD_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RE1LD_0RG0LB_1LB0RF_1LE1RD_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17814_04 : ~halts (TM_from_str "1RB---_1LC1RA_0LE1RD_0LG0RB_1RC0LF_1RA1LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RE1LD_0RG0LB_1LC0RF_1LA1RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17814_05 : ~halts (TM_from_str "1RB---_1LC1RA_1RG0LD_1LE1LG_1RF0LC_1RB0RC_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LG0RD_1RE1RG_1LF0RC_1LB0LC_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G C [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17814_06 : ~halts (TM_from_str "1RB---_1LC1RB_0RG1LD_1LE0LE_1LF1LD_1LB0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LG1RD_1RE0RE_1RF1RD_1RB0LG_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17814_07 : ~halts (TM_from_str "1RB---_1LC1RD_0LF0RD_0RE1LD_0LA0RB_0LG0LC_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RF0LD_0LE1RD_0RA0LB_0RG0RC_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17814_08 : ~halts (TM_from_str "1RB---_1LC1RD_1RF0LD_1LE0LG_0LC0LB_0RG0RA_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LF0RD_1RE0RG_0RC0RB_0LG0LA_0LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17814_09 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1LE1LG_0RF0RA_1RB1RC_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1RE1RG_0LF0LA_1LB1LC_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17814_10 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_0RD0LB_0LG0LB_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_0LD0RB_0RG0RB_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17814_11 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_0RD0RA_0LG0LB_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_0LD0LA_0RG0RB_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17814_12 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_0RD0RD_0LG0LB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_0LD0LD_0RG0RB_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17814_13 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_1LB0RD_0LG0LB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_1RB0LD_0RG0RB_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17814_14 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1LB0LC_1LA1LG_0RB1RF_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_1RB0RC_1RA1RG_0LB1LF_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
