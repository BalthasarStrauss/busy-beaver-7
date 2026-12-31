(* SBC7_15206.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15206) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15206_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LA---_0LF1LF_0LC0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE0RD_1RA---_0RF1RF_0RC0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15206_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LA0RG_0LF1LD_0LC0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE0RD_1RA0LG_0RF1RD_0RC0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15206_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LC0LB_0RB0RF_1RA0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15206_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LE1RE_0RF0LD_0RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_15206_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RF0LD_1LE1RE_0RF0RF_0RA0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_15206_05 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RF1LD_0RB---_1RG1LF_0LG0LC_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15206_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RG0LD_1LA---_0LF1LA_0LC0RA_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1LG0RD_1RA---_0RF1RA_0RC0LA_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15206_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RG0LD_1LA---_0LF1LA_0LC0RA_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1LG0RD_1RA---_0RF1RA_0RC0LA_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15206_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RG0LD_1LA---_0LF1LA_0LC0RA_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1LG0RD_1RA---_0RF1RA_0RC0LA_0RF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15206_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RG1RD_1RC1LE_0RA0LF_0LD1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15206_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_---1RD_1LA1LE_1RA0LD_0RA0LC_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15206_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_---1RD_1LA1LE_1RA0LD_0RA0LD_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15206_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_---1RD_1LA1LE_1RA0LD_0RA1LA_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_15206_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1LE0RC_1RB1LB_0RA1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1RE0LC_1LB1RB_0LA1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [1;1;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_15206_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LD_0RE1LB_1LF0LG_1RA0RB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.
