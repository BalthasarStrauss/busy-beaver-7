(* SBC7_17697.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17697) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17697_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LF_0RD0LB_1RA0LF_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE0RF_0LD0RB_1LA0RF_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17697_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LF_0RD0LB_1RA1LE_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE0RF_0LD0RB_1LA1RE_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17697_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0RD_0LF1RE_0RC0RG_1LA1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0LD_0RF1LE_0LC0LG_1RA1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17697_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1LF1LE_1LD0LD_1LA1LG_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1RF1RE_1RD0RD_1RA1RG_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17697_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1RB1LE_1LF0LD_0LG1LA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1LB1RE_1RF0RD_0RG1RA_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17697_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0LD_0RE1LA_0LC1LB_1LA0LE_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0RD_0LE1RA_0RC1RB_1RA0RE_1LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17697_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_0LC1LE_1LB0RF_1RB0LD_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_0RC1RE_1RB0LF_1LB0RD_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17697_07 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LD_1LE0LG_0RF0LE_0LB1RB_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD1RD_1RE0RG_0LF0RE_0RB1LB_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17697_08 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LE0RA_1LF0LG_1LA1RC_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RE0LA_1RF0RG_1RA1LC_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17697_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RE1LD_1LE1LF_1RD0LA_0LC0RG_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE1RD_1RE1RF_1LD0RA_0RC0LG_0LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17697_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RG0LD_1LE1LA_0LF0LF_0LC1LB_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LG0RD_1RE1RA_0RF0RF_0RC1RB_1LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17697_11 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1LD_0RE1RG_0RC1RE_0LG0LD_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1RD_0LE1LG_0LC1LE_0RG0RD_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17697_12 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0RD_1RG1RC_0LA0LF_1LB0LB_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RE0LD_1LG1LC_0RA0RF_1RB0RB_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G B F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17697_13 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1LG1RE_0LF1RE_0LD0RC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_1RG1LE_0RF1LE_0RD0LC_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17697_14 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1LG1RE_0LF1RE_0LD0RC_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_1RG1LE_0RF1LE_0RD0LC_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
